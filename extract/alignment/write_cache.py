"""Validate hand-authored alignment answers and write the response cache.

Answer format in extract/alignment/answers.yaml:

```
concept-id:
  label: exact|more_general|more_specific|reformulated|none
  confidence: 0.0-1.0
  justification: one line
  realizations: [[node-id, role], ...]   # omitted when label is none
```
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path

import yaml

LABELS = {"exact", "more_general", "more_specific", "reformulated", "none"}
ROLES = {"defines", "characterizes", "twin"}

from .align_common import write_response

AGENT_MODEL = "SWE-2.1-Max"


def load_jsonl(path: Path):
    return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--answers", type=Path, default=Path("extract/alignment/answers.yaml"))
    parser.add_argument("--judson-concepts", type=Path, default=Path("data/concepts/judson_concepts.jsonl"))
    parser.add_argument("--mathlib-nodes", type=Path, default=Path("data/mathlib/nodes.jsonl"))
    args = parser.parse_args()

    answers = yaml.safe_load(args.answers.read_text(encoding="utf-8")) or {}
    concepts = {c["id"] for c in load_jsonl(args.judson_concepts)}
    mathlib = {n["id"] for n in load_jsonl(args.mathlib_nodes)}

    errors = []
    written = 0
    for concept_id, entry in sorted(answers.items()):
        if concept_id not in concepts:
            errors.append(f"unknown judson concept {concept_id!r}")
            continue
        label = entry.get("label")
        if label not in LABELS:
            errors.append(f"{concept_id}: bad label {label!r}")
            continue
        confidence = float(entry.get("confidence", 0.0))
        if not 0.0 <= confidence <= 1.0:
            errors.append(f"{concept_id}: confidence out of range")
            continue
        justification = str(entry.get("justification", ""))
        realizations = []
        for row in entry.get("realizations") or []:
            node_id, role = row[0], row[1]
            if node_id not in mathlib:
                errors.append(f"{concept_id}: unknown mathlib node {node_id!r}")
                continue
            if role not in ROLES or role in ("mention",):
                errors.append(f"{concept_id}: bad role {role!r}")
                continue
            realizations.append({"node_id": node_id, "role": role})
        if label == "none" and realizations:
            errors.append(f"{concept_id}: label none but has realizations")
            continue
        if label != "none" and not realizations:
            errors.append(f"{concept_id}: label {label} but no realizations")
            continue
        response = {
            "label": label,
            "confidence": confidence,
            "justification": justification,
            "realizations": realizations,
        }
        write_response(concept_id, AGENT_MODEL, response)
        written += 1

    if errors:
        for error in errors[:20]:
            print("ERROR:", error)
        print(f"{len(errors)} errors, {written} written")
        return 1
    missing = sorted(concepts - set(answers))
    print(json.dumps({"written": written, "uncovered_concepts": len(missing), "missing_sample": missing[:10]}, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
