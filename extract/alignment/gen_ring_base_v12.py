"""Generate the ring-theory v1.2 base alignment (Brief 5 Part A).

Merges the frozen v1 tables with the v1.2 overrides (ring_v12_overrides.py)
and writes data/alignment/rings_v1.2/base_all.jsonl. v1 inputs are never
modified; rows not overridden carry over unchanged.

Usage: python -m extract.alignment.gen_ring_base_v12
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def load_jsonl(path):
    return [json.loads(l) for l in open(path, encoding="utf-8") if l.strip()]


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--nodes", type=Path, default=ROOT / "data/mathlib_rings3/nodes.jsonl")
    parser.add_argument("--out", type=Path, default=ROOT / "data/alignment/rings_v1.2/base_all.jsonl")
    args = parser.parse_args()

    from extract.alignment.gen_ring_base import DEFS
    from extract.alignment.ring_results_table import RESULTS
    from extract.alignment.ring_v12_overrides import DEFS_V12, RESULTS_V12

    tables = dict(DEFS)
    tables.update(RESULTS)
    overridden = []
    for cid, entry in list(DEFS_V12.items()) + list(RESULTS_V12.items()):
        tables[cid] = entry
        overridden.append(cid)

    nodes = {n["id"] for n in load_jsonl(args.nodes)}
    rows = []
    missing = []
    for cid, entry in sorted(tables.items()):
        label, conf, realizations, justification = entry[:4]
        mismatches = entry[4] if len(entry) > 4 else None
        reals = []
        for nid, role in realizations:
            if nid not in nodes:
                missing.append((cid, nid))
                continue
            reals.append({"source": "mathlib", "node_id": nid, "role": role, "seed": False})
        row = {
            "judson_concept_id": cid,
            "label": label,
            "confidence": conf,
            "justification": justification,
            "mathlib_realizations": reals,
            "typeclass_general": False,
            "lean_verified": "not_applicable",
        }
        if mismatches:
            row["convention_mismatch"] = mismatches
        rows.append(row)

    ring_ids = {l.strip() for l in open(ROOT / "cache/ring_concept_ids.txt").read().splitlines() if l.strip()}
    covered = set(tables)
    for cid in sorted(ring_ids - covered):
        if "example" in cid:
            rows.append({
                "judson_concept_id": cid,
                "label": "none",
                "confidence": 0.6,
                "justification": "worked example instantiating definitions; mathlib has no worked-example registry to align it to",
                "mathlib_realizations": [],
                "typeclass_general": False,
                "lean_verified": "not_applicable",
            })
        else:
            print(f"WARNING: non-example concept {cid} has no authored alignment row")

    rows = [r for r in rows if r["judson_concept_id"] in ring_ids]

    args.out.parent.mkdir(parents=True, exist_ok=True)
    with open(args.out, "w", encoding="utf-8", newline="\n") as fh:
        for row in rows:
            fh.write(json.dumps(row, ensure_ascii=False, sort_keys=True) + "\n")
    print(f"wrote {len(rows)} rows ({len(overridden)} v1.2 overrides applied); missing ids: {len(missing)}")
    for cid, nid in missing:
        print(f"  MISSING {cid}: {nid}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
