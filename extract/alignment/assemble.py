"""Assemble data/alignment/alignment.jsonl from the response cache."""

from __future__ import annotations

import argparse
import json
from pathlib import Path

from schema.models import AlignmentRecord, Realization

from .align_common import CACHE_ROOT, cache_path

AGENT_MODEL = "SWE-2.1-Max"


def load_jsonl(path: Path):
    return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--judson-concepts", type=Path, default=Path("data/concepts/judson_concepts.jsonl"))
    parser.add_argument("--out", type=Path, default=Path("data/alignment/alignment.jsonl"))
    parser.add_argument("--cache-root", type=Path, default=CACHE_ROOT)
    args = parser.parse_args()

    concepts = load_jsonl(args.judson_concepts)
    rows = []
    missing = []
    for concept in sorted(concepts, key=lambda c: c["id"]):
        path = cache_path(concept["id"], AGENT_MODEL, args.cache_root)
        if not path.exists():
            missing.append(concept["id"])
            continue
        payload = json.loads(path.read_text(encoding="utf-8"))
        response = payload["response"]
        record = AlignmentRecord(
            judson_concept_id=concept["id"],
            label=response["label"],
            confidence=response["confidence"],
            justification=response["justification"],
            mathlib_realizations=[
                Realization(source="mathlib", node_id=r["node_id"], role=r["role"])
                for r in response.get("realizations", [])
            ],
        )
        rows.append(record.model_dump(mode="json"))

    args.out.parent.mkdir(parents=True, exist_ok=True)
    with args.out.open("w", encoding="utf-8", newline="\n") as handle:
        for row in rows:
            handle.write(json.dumps(row, ensure_ascii=False, sort_keys=True) + "\n")
    labels = {}
    for row in rows:
        labels[row["label"]] = labels.get(row["label"], 0) + 1
    print(json.dumps({"alignments": len(rows), "missing": len(missing), "labels": labels}, sort_keys=True))
    if missing:
        print("missing sample:", missing[:8])
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
