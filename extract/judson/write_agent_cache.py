"""Validate hand-written agent answers and write the layer-2 response cache.

The answer file is intentionally compact. Each entry has the form

```
block-id:
  s: [[candidate-id, confidence, evidence-snippet], ...]
  p: [[candidate-id, confidence, evidence-snippet], ...]
```

The compiler prefixes the evidence with the target section id. It writes two
cache families: `without_xrefs` exactly as authored, and `with_xrefs` with the
same mathematical dependencies plus any explicit visible xref dependency that
points to an earlier candidate. That union is the correct behavior for the
run in which xref identities are visible in the prompt input.
"""

from __future__ import annotations

import argparse
from pathlib import Path
from typing import Any

import yaml

from schema.models import LLMEdgeUse, LLMExtractionResponse

from .llm_common import (
    PROMPT_FILE,
    cache_path,
    candidates_for,
    load_records,
    prompt_version,
    validate_response_ids,
    write_response,
)

AGENT_MODEL = "SWE-2.1-Max"


def compact_uses(rows: list[list[Any]], section: str) -> list[LLMEdgeUse]:
    uses: list[LLMEdgeUse] = []
    for row in rows:
        if len(row) == 2:
            node_id, confidence = row
            snippet = "used in the mathematical argument"
        elif len(row) == 3:
            node_id, confidence, snippet = row
        else:
            raise ValueError(f"compact use rows must have 2 or 3 fields: {row!r}")
        evidence = f"{section}: {snippet}"
        if len(evidence.split()) > 28:
            raise ValueError(f"evidence is too long: {evidence!r}")
        uses.append(LLMEdgeUse(id=str(node_id), confidence=float(confidence), evidence=evidence))
    return uses


def explicit_xref_uses(
    target: dict[str, Any], candidates: list[dict[str, Any]], relation: str
) -> list[LLMEdgeUse]:
    candidate_ids = {record["id"] for record in candidates}
    key = "statement" if relation == "statement_uses" else "proof"
    uses: list[LLMEdgeUse] = []
    location_word = "statement" if relation == "statement_uses" else "proof"
    for target_id in target["xrefs"][key]:
        if target_id in candidate_ids:
            uses.append(
                LLMEdgeUse(
                    id=target_id,
                    confidence=0.99,
                    evidence=f"{target['section']}: explicit cross-reference in {location_word}",
                )
            )
    return uses


def merge_uses(base: list[LLMEdgeUse], extra: list[LLMEdgeUse]) -> list[LLMEdgeUse]:
    merged = {use.id: use for use in base}
    for use in extra:
        merged.setdefault(use.id, use)
    return [merged[key] for key in sorted(merged)]


def compile_answers(answer_path: Path, cache_dir: Path, data_dir: Path, model: str) -> dict[str, int]:
    answers = yaml.safe_load(answer_path.read_text(encoding="utf-8")) or {}
    records = load_records(data_dir)
    by_id = {record["id"]: record for record in records if record["theorem_like"]}
    missing_answer_blocks = sorted(set(by_id) - set(answers))
    unknown_answer_blocks = sorted(set(answers) - set(by_id))
    if unknown_answer_blocks:
        raise ValueError("answers contain unknown/non-theorem blocks: " + ", ".join(unknown_answer_blocks))

    counts = {"without_xrefs": 0, "with_xrefs": 0}
    written_blocks: set[str] = set()
    for block_id, payload in answers.items():
        target = by_id[block_id]
        candidates = candidates_for(records, target)
        statement = compact_uses(payload.get("s") or [], target["section"])
        proof = compact_uses(payload.get("p") or [], target["section"])
        stripped = LLMExtractionResponse(block_id=block_id, statement_uses=statement, proof_uses=proof)
        validate_response_ids(stripped, candidates, block_id)
        for variant, response in [
            ("without_xrefs", stripped),
            (
                "with_xrefs",
                LLMExtractionResponse(
                    block_id=block_id,
                    statement_uses=merge_uses(statement, explicit_xref_uses(target, candidates, "statement_uses")),
                    proof_uses=merge_uses(proof, explicit_xref_uses(target, candidates, "proof_uses")),
                ),
            ),
        ]:
            validate_response_ids(response, candidates, block_id)
            version = prompt_version(PROMPT_FILE, variant)  # type: ignore[arg-type]
            path = cache_path(cache_dir, version, block_id, "agent", model)
            write_response(path, response)
            counts[variant] += 1
        written_blocks.add(block_id)

    if missing_answer_blocks:
        print("warning: no authored answers for " + ", ".join(missing_answer_blocks))
    counts["blocks"] = len(written_blocks)
    return counts


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--answers", type=Path, default=Path("extract/judson/agent_answers.yaml"))
    parser.add_argument("--cache", type=Path, default=Path("cache"))
    parser.add_argument("--data", type=Path, default=Path("data/judson"))
    parser.add_argument("--model", default=AGENT_MODEL)
    args = parser.parse_args(argv)
    counts = compile_answers(args.answers, args.cache, args.data, args.model)
    print(f"wrote agent cache responses for {counts['blocks']} blocks: {counts}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
