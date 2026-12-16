"""Build the Judson side of the concept layer.

Reads the hand-authored spec in extract/concepts/judson_concepts.yaml, assigns
every remaining Judson node a 1:1 auto-concept, validates that every node
belongs to exactly one concept, and writes:

- data/concepts/judson_concepts.jsonl  (Judson-side concept nodes)
- data/concepts/judson_merges.jsonl    (one row per non-trivial merge)

Auto-concept rules:
- theorem-like blocks -> kind `result`, id = node id minus any `judson-` prefix
- examples            -> kind `concept`, id = node id minus any `judson-` prefix
- unmerged terms      -> kind `concept`, id = term name slugged, or node id
"""

from __future__ import annotations

import argparse
import json
import re
from pathlib import Path

import yaml

from schema.models import ConceptNode, JudsonMerge, Realization

THEOREM_LIKE = {"theorem", "proposition", "lemma", "corollary"}


def load_jsonl(path: Path) -> list[dict]:
    return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]


def write_jsonl(path: Path, rows: list[dict]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", encoding="utf-8", newline="\n") as handle:
        for row in rows:
            handle.write(json.dumps(row, ensure_ascii=False, sort_keys=True) + "\n")


def slugify(text: str) -> str:
    text = text.lower()
    text = re.sub(r"[^a-z0-9]+", "-", text)
    return text.strip("-") or "unnamed"


def auto_id(node_id: str) -> str:
    return node_id.removeprefix("judson-").removeprefix("ernst-")


def build(spec_path: Path, nodes_path: Path, out_dir: Path, source: str = "judson", result_kinds: frozenset[str] = THEOREM_LIKE) -> dict:
    spec = yaml.safe_load(spec_path.read_text(encoding="utf-8")) or {}
    nodes = load_jsonl(nodes_path)
    by_id = {node["id"]: node for node in nodes}

    concepts: dict[str, ConceptNode] = {}
    merges: list[JudsonMerge] = []
    assigned: dict[str, str] = {}  # node id -> concept id

    def assign(node_id: str, concept_id: str, role: str, seed: bool = False) -> None:
        if node_id not in by_id:
            raise ValueError(f"spec references unknown judson node {node_id!r}")
        if node_id in assigned:
            raise ValueError(f"node {node_id!r} assigned to both {assigned[node_id]!r} and {concept_id!r}")
        assigned[node_id] = concept_id

    for concept_id, entry in (spec.get("concepts") or {}).items():
        realizations: list[Realization] = []
        defines = entry.get("defines")
        if not defines:
            raise ValueError(f"concept {concept_id!r} has no defines realization")
        assign(defines, concept_id, "defines")
        realizations.append(Realization(source=source, node_id=defines, role="defines"))
        for row in entry.get("mentions") or []:
            node_id, reason = row[0], (row[1] if len(row) > 1 else "synonym or duplicate term")
            assign(node_id, concept_id, "mention")
            realizations.append(Realization(source=source, node_id=node_id, role="mention"))
            merges.append(
                JudsonMerge(
                    concept_id=concept_id,
                    defines=defines,
                    merged_node=node_id,
                    role="mention",
                    reason=reason,
                )
            )
        # optional extra judson realizations with explicit roles (e.g. a theorem block
        # that is the main statement of a result concept defined elsewhere)
        for row in entry.get("extra_realizations") or []:
            node_id, role = row[0], row[1]
            reason = row[2] if len(row) > 2 else "additional realization"
            assign(node_id, concept_id, role)
            realizations.append(Realization(source=source, node_id=node_id, role=role))  # type: ignore[arg-type]
            merges.append(
                JudsonMerge(
                    concept_id=concept_id, defines=defines, merged_node=node_id,
                    role=role, reason=reason,  # type: ignore[arg-type]
                )
            )
        concepts[concept_id] = ConceptNode(
            id=concept_id,
            name=entry["name"],
            description=entry.get("description", ""),
            aliases=entry.get("aliases") or [],
            kind=entry.get("kind", "concept"),
            realizations=realizations,
        )

    # result-concept id overrides from the spec
    result_overrides: dict[str, str] = spec.get("result_ids") or {}
    example_overrides: dict[str, str] = spec.get("example_ids") or {}
    names_overrides: dict[str, str] = spec.get("concept_names") or {}
    desc_overrides: dict[str, str] = spec.get("concept_descriptions") or {}

    collisions: dict[str, str] = {}
    for node in nodes:
        node_id = node["id"]
        if node_id in assigned:
            continue
        kind = node["kind"]
        concept_id = auto_id(node_id)
        if kind in result_kinds:
            concept_id = result_overrides.get(node_id, concept_id)
            concept_kind = "result"
        elif kind == "example":
            concept_id = example_overrides.get(node_id, concept_id)
            concept_kind = "concept"
        elif kind == "term":
            concept_id = example_overrides.get(node_id, slugify(node["name"]))
            concept_kind = "concept"
        elif kind == "definition":
            concept_id = example_overrides.get(node_id, concept_id)
            concept_kind = "concept"
        else:
            raise ValueError(f"unexpected judson node kind {kind!r}")
        if concept_id in concepts or concept_id in collisions:
            raise ValueError(f"auto concept id collision: {concept_id!r} for {node_id!r}")
        collisions[concept_id] = node_id
        assigned[node_id] = concept_id
        concepts[concept_id] = ConceptNode(
            id=concept_id,
            name=names_overrides.get(concept_id, node["name"]),
            description=desc_overrides.get(concept_id, ""),
            aliases=[],
            kind=concept_kind,
            realizations=[Realization(source=source, node_id=node_id, role="defines")],
        )

    missing = [node["id"] for node in nodes if node["id"] not in assigned]
    if missing:
        raise ValueError(f"unassigned judson nodes: {missing[:10]}")

    ordered = sorted(concepts.values(), key=lambda c: c.id)
    write_jsonl(out_dir / f"{source}_concepts.jsonl", [c.model_dump(mode="json") for c in ordered])
    merge_rows = sorted(merges, key=lambda m: (m.concept_id, m.merged_node))
    write_jsonl(out_dir / f"{source}_merges.jsonl", [m.model_dump(mode="json") for m in merge_rows])
    stats = {
        "concepts": len(ordered),
        "result_concepts": sum(1 for c in ordered if c.kind == "result"),
        "merges_logged": len(merge_rows),
        "judson_nodes": len(nodes),
    }
    print(json.dumps(stats, sort_keys=True))
    return stats


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--spec", type=Path, default=Path("extract/concepts/judson_concepts.yaml"))
    parser.add_argument("--nodes", type=Path, default=Path("data/judson/nodes.jsonl"))
    parser.add_argument("--out", type=Path, default=Path("data/concepts"))
    parser.add_argument("--source", default="judson")
    parser.add_argument("--result-kinds", default=None,
                        help="comma-separated kinds treated as result concepts (default: theorem-like)")
    args = parser.parse_args()
    result_kinds = frozenset(args.result_kinds.split(",")) if args.result_kinds else THEOREM_LIKE
    build(args.spec, args.nodes, args.out, source=args.source, result_kinds=result_kinds)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
