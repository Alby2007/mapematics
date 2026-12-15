"""Run/assemble Judson layer-2 dependency extraction."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Any

from schema.models import Edge, LLMExtractionResponse
from schema.validate import load_edges, load_nodes, validate_graph

from .backends import backend_from_name
from .llm_common import (
    PROMPT_FILE,
    InputVariant,
    cache_path,
    candidates_for,
    load_records,
    load_response,
    prompt_version,
    render_prompt,
    safe_model_name,
    validate_response_ids,
    write_response,
)
from .parse_pretext import write_jsonl


def responses_to_edges(responses: list[LLMExtractionResponse]) -> list[Edge]:
    seen: set[tuple[str, str, str]] = set()
    edges: list[Edge] = []
    for response in responses:
        for relation, uses in [("statement_uses", response.statement_uses), ("proof_uses", response.proof_uses)]:
            for use in uses:
                key = (response.block_id, use.id, relation)
                if key in seen:
                    continue
                seen.add(key)
                edges.append(
                    Edge(
                        src=response.block_id,
                        dst=use.id,
                        relation=relation,  # type: ignore[arg-type]
                        provenance="llm",
                        confidence=use.confidence,
                        evidence=use.evidence,
                    )
                )
    return edges


def sort_edges(edges: list[Edge], node_order: dict[str, int]) -> list[Edge]:
    return sorted(
        edges,
        key=lambda edge: (
            node_order.get(edge.src, 10**9),
            edge.src,
            edge.provenance,
            edge.relation,
            node_order.get(edge.dst, 10**9),
            edge.dst,
        ),
    )


def assemble(args: argparse.Namespace) -> dict[str, Any]:
    records = load_records(args.data)
    theorem_like = [record for record in records if record["theorem_like"]]
    if args.limit:
        theorem_like = theorem_like[: args.limit]
    template = PROMPT_FILE.read_text(encoding="utf-8")
    version = prompt_version(PROMPT_FILE, args.input_variant)
    backend = backend_from_name(args.backend, args.model)

    responses: list[LLMExtractionResponse] = []
    missing: list[tuple[str, Path]] = []
    prompt_dir = args.cache / "rendered_prompts" / args.input_variant
    for target in theorem_like:
        candidates = candidates_for(records, target)
        prompt = render_prompt(template, target, candidates, args.input_variant)
        path = cache_path(args.cache, version, target["id"], backend.name, backend.model)
        if args.write_prompts:
            prompt_dir.mkdir(parents=True, exist_ok=True)
            (prompt_dir / f"{target['id']}.txt").write_text(prompt, encoding="utf-8", newline="\n")
        if path.exists():
            response = load_response(path)
        elif backend.name == "agent":
            missing.append((target["id"], path))
            continue
        else:
            payload = backend.complete(prompt)
            response = LLMExtractionResponse.model_validate(payload)
            validate_response_ids(response, candidates, target["id"])
            write_response(path, response)
        validate_response_ids(response, candidates, target["id"])
        responses.append(response)

    if missing:
        lines = "\n".join(f"  {block_id}: {path}" for block_id, path in missing)
        raise FileNotFoundError(f"missing {len(missing)} agent cache responses:\n{lines}")

    llm_edges = responses_to_edges(responses)
    node_rows = load_nodes(args.data / "nodes.jsonl")
    node_order = {node.id: index for index, node in enumerate(node_rows)}
    llm_edges = sort_edges(llm_edges, node_order)
    suffix = f"{args.input_variant}.{backend.name}.{safe_model_name(backend.model)}"
    llm_path = args.data / f"edges.llm.{suffix}.jsonl"
    write_jsonl(llm_path, [edge.model_dump(mode="json", exclude_none=True) for edge in llm_edges])

    result: dict[str, Any] = {
        "responses": len(responses),
        "llm_edges": len(llm_edges),
        "llm_edge_file": str(llm_path),
        "backend": backend.name,
        "model": backend.model,
        "input_variant": args.input_variant,
    }

    if args.write_final:
        xref_edges = load_edges(args.data / "edges.xref.jsonl")
        merged = sort_edges(xref_edges + llm_edges, node_order)
        errors = validate_graph(node_rows, merged)
        if errors:
            raise ValueError("merged graph is invalid: " + "; ".join(errors[:20]))
        write_jsonl(args.data / "edges.jsonl", [edge.model_dump(mode="json", exclude_none=True) for edge in merged])
        result["final_edges"] = len(merged)
        result["xref_edges"] = len(xref_edges)
    return result


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--data", type=Path, default=Path("data/judson"))
    parser.add_argument("--cache", type=Path, default=Path("cache"))
    parser.add_argument("--backend", choices=["agent", "api"], default="agent")
    parser.add_argument("--model")
    parser.add_argument("--input-variant", choices=["with_xrefs", "without_xrefs"], default="with_xrefs")
    parser.add_argument("--write-final", action="store_true")
    parser.add_argument("--write-prompts", action="store_true")
    parser.add_argument("--limit", type=int, default=0)
    args = parser.parse_args(argv)
    result = assemble(args)
    print(json.dumps(result, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
