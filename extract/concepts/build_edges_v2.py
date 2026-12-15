"""Apply the hand-authored sense re-pointings to produce edges.v2.jsonl.

Writes:
- data/judson/edges.v2.jsonl          (v1 edges with re-pointings applied)
- data/judson/edges.v2.changes.jsonl  (the change log)

Validates that v2 differs from v1 exactly by the logged re-pointings.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path

import yaml

from schema.models import EdgeChange


def load_jsonl(path: Path) -> list[dict]:
    return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]


def write_jsonl(path: Path, rows: list[dict]) -> None:
    with path.open("w", encoding="utf-8", newline="\n") as handle:
        for row in rows:
            handle.write(json.dumps(row, ensure_ascii=False, sort_keys=True) + "\n")


def key(edge: dict) -> tuple:
    return (edge["src"], edge["dst"], edge["relation"], edge["provenance"])


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--edges", type=Path, default=Path("data/judson/edges.jsonl"))
    parser.add_argument("--spec", type=Path, default=Path("extract/concepts/edges_v2_changes.yaml"))
    parser.add_argument("--out", type=Path, default=Path("data/judson/edges.v2.jsonl"))
    parser.add_argument("--log", type=Path, default=Path("data/judson/edges.v2.changes.jsonl"))
    args = parser.parse_args()

    edges = load_jsonl(args.edges)
    spec = yaml.safe_load(args.spec.read_text(encoding="utf-8"))
    changes = []
    for row in spec["changes"]:
        src, relation, old_dst, new_dst, reason = row
        changes.append(
            EdgeChange(src=src, relation=relation, old_dst=old_dst, new_dst=new_dst, provenance="llm", reason=reason)
        )

    remaining = {(c.src, c.relation, c.old_dst): c for c in changes}
    v2 = []
    applied = []
    for edge in edges:
        lookup = (edge["src"], edge["relation"], edge["dst"])
        change = remaining.pop(lookup, None)
        if change is not None:
            edge = dict(edge)
            edge["dst"] = change.new_dst
            applied.append(change)
        v2.append(edge)
    if remaining:
        raise ValueError(f"changes did not match any v1 edge: {sorted(remaining)}")

    # validate: v2 differs from v1 exactly by the applied re-pointings
    v1_keys = sorted(key(e) for e in edges)
    v2_keys = sorted(key(e) for e in v2)
    removed = sorted(set(v1_keys) - set(v2_keys))
    added = sorted(set(v2_keys) - set(v1_keys))
    expected_removed = sorted((c.src, c.old_dst, c.relation, c.provenance) for c in applied)
    expected_added = sorted((c.src, c.new_dst, c.relation, c.provenance) for c in applied)
    if removed != expected_removed or added != expected_added:
        raise ValueError(f"v2 diff mismatch: removed={removed[:3]} added={added[:3]}")

    write_jsonl(args.out, v2)
    write_jsonl(args.log, [c.model_dump(mode="json") for c in sorted(applied, key=lambda c: (c.src, c.relation))])
    print(json.dumps({"v1_edges": len(edges), "v2_edges": len(v2), "repointed": len(applied)}, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
