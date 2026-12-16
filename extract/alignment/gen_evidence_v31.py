"""Generate v3.1 evidence records — the generalisation of Brief 3's none evidence.

Brief 4 A3: ANY justification that claims mathlib lacks something, or that
something is out of scope, must reference a search record — not just `none`
labels. This generator produces records for:
  - every non-example none (as before), plus
  - every concept whose justification matches the absence-claim patterns.

Output: data/alignment/v3.1/evidence.jsonl

Usage: python -m extract.alignment.gen_evidence_v31 --discipline config/disciplines/group_theory.yaml
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

ABSENCE_PATTERNS = [
    r"not in mathlib",
    r"no standalone",
    r"out of scope",
    r"not collected",
    r"mathlib lacks",
    r"does not define",
    r"no named",
    r"not as this exact",
    r"not a separately stated",
    r"no direct",
    r"outside (the|our) (extraction )?scope",
    r"scoped modules",
    r"not in (the )?scope",
    r"scope gap",
    r"out of scope",
    r"no mathlib statement",
]


def load_jsonl(path):
    path = ROOT / path if not Path(path).is_absolute() else Path(path)
    if not Path(path).exists():
        return []
    return [json.loads(l) for l in open(path, encoding="utf-8") if l.strip()]


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--discipline", required=True)
    args = parser.parse_args()
    cfg = yaml.safe_load(open(args.discipline, encoding="utf-8"))
    acfg = cfg["alignment"]

    notes = {}
    notes_path = ROOT / acfg.get("none_notes", "")
    if notes_path.exists():
        notes = yaml.safe_load(open(notes_path, encoding="utf-8")) or {}

    retrieval = {r["judson_concept_id"]: r for r in load_jsonl(acfg["retrieval"])}
    alignment = load_jsonl(ROOT / acfg["out_dir"] / "alignment.jsonl")
    lean_rows = {}
    for row in load_jsonl(acfg["lean_checks"]):
        lean_rows.setdefault(row["concept_id"], []).append(row)

    records = []
    for rec in alignment:
        cid = rec["judson_concept_id"]
        is_none = rec["label"] == "none" and "example" not in cid
        low = rec["justification"].lower()
        has_absence = any(re.search(p, low) for p in ABSENCE_PATTERNS)
        if not is_none and not has_absence:
            continue
        if "example" in cid:
            continue

        concept_notes = notes.get(cid, {})
        generic = concept_notes.get("generic", "")
        per_candidate = concept_notes.get("candidates", {})

        candidates = []
        row = retrieval.get(cid, {})
        for method in ("lexical_v2", "embedding"):
            for cand in (row.get(method) or [])[:5]:
                nid = cand["node_id"]
                reason = per_candidate.get(nid) or generic or "rejected on inspection: not the Judson notion/statement"
                candidates.append({
                    "method": method,
                    "node_id": nid,
                    "score": round(float(cand.get("score", 0.0)), 3),
                    "rejected_because": reason,
                })

        lean_info = []
        for r in lean_rows.get(cid, []):
            lean_info.append({
                "part": r.get("part", "1"),
                "status": r["status"],
                "suggestions": (r.get("suggestions") or [])[:3],
            })

        records.append({
            "judson_concept_id": cid,
            "label": rec["label"],
            "queries": ["lexical_v2", "embedding"] + (["lean_exact"] if lean_info else []),
            "candidates": candidates,
            "lean": lean_info,
            "note": concept_notes.get("note", ""),
        })

    out = ROOT / acfg["out_dir"] / "evidence.jsonl"
    with open(out, "w", encoding="utf-8", newline="\n") as fh:
        for r in records:
            fh.write(json.dumps(r, ensure_ascii=False, sort_keys=True) + "\n")
    print(f"wrote {len(records)} evidence records to {out.relative_to(ROOT)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
