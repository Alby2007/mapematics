"""Build the union alignment for the four-discipline concept graph.

Concatenates judson v3.1 (groups) + rings v1.2 + the fields alignment and
applies the documented cross-discipline corrections overlay: rows in the
frozen alignments whose absence claims are falsified by the wider fields
extraction scope. The frozen files are never modified — corrections land
only in the union, which is a derived artifact.

Brief 7 A2 overlay entries (each verified against the fields scope):
- linear-transformation: LinearMap exists as a boundary node — the frozen
  v3.1 row's 'outside the group extraction scope' wording is a leftover
- primitive-root-of-unity / roots-of-unity: IsPrimitiveRoot / rootsOfUnity
  are boundary nodes in the fields graph
- char-p-contains-zp / char-zero-contains-rationals: Subfield.botEquivZMod /
  Subfield.botEquivRat are in scope in field theory

Usage: PYTHONIOENCODING=utf-8 .venv/Scripts/python -m extract.alignment.build_union \
         --fields data/alignment/fields_v2/alignment.jsonl \
         --out data/alignment/fields_v2/alignment_union.jsonl
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def load_jsonl(path):
    return [json.loads(l) for l in open(path, encoding='utf-8') if l.strip()]


# documented corrections to frozen rows, applied in the union only
OVERLAY = {
    "linear-transformation": {
        "label": "more_general",
        "confidence": 0.8,
        "justification": "a linear transformation of vector spaces — mathlib's LinearMap "
                         "(linear maps of modules over semirings, boundary node in "
                         "Mathlib/Algebra/Module/LinearMap/Defs.lean, validated per the "
                         "Ernst v2 boundary convention). more_general: semiring modules "
                         "rather than field vector spaces. The frozen v3.1 row's "
                         "'outside the group extraction scope' wording is a leftover "
                         "from the group-only extraction (Brief 7 A2 stale-scope fix).",
        "mathlib_realizations": [
            {"source": "mathlib", "node_id": "LinearMap", "role": "defines", "seed": False},
        ],
    },
    "primitive-root-of-unity": {
        "label": "exact",
        "confidence": 0.85,
        "justification": "a primitive nth root of unity generates the group of nth roots — "
                         "exactly IsPrimitiveRoot zeta n (boundary node in "
                         "Mathlib/RingTheory/RootsOfUnity/PrimitiveRoots, validated per the "
                         "Ernst v2 boundary convention). The frozen v3.1 absence claim is "
                         "falsified by the fields extraction scope.",
        "mathlib_realizations": [
            {"source": "mathlib", "node_id": "IsPrimitiveRoot", "role": "defines", "seed": False},
        ],
    },
    "roots-of-unity": {
        "label": "exact",
        "confidence": 0.8,
        "justification": "the group of nth roots of unity — mathlib's rootsOfUnity n K is "
                         "exactly that subgroup of the units (boundary node, validated per "
                         "the Ernst v2 boundary convention). The frozen v3.1 absence claim "
                         "is falsified by the fields extraction scope.",
        "mathlib_realizations": [
            {"source": "mathlib", "node_id": "rootsOfUnity", "role": "defines", "seed": False},
        ],
    },
    "char-p-contains-zp": {
        "label": "exact",
        "confidence": 0.85,
        "justification": "a field of characteristic p contains a subfield isomorphic to "
                         "ZMod p — exactly Subfield.botEquivZMod: the bottom subfield is "
                         "ring-equivalent to ZMod p. The frozen rings-v1.2 absence claim "
                         "is falsified by the fields extraction scope.",
        "mathlib_realizations": [
            {"source": "mathlib", "node_id": "Subfield.botEquivZMod", "role": "characterizes", "seed": False},
        ],
    },
    "char-zero-contains-rationals": {
        "label": "exact",
        "confidence": 0.85,
        "justification": "a field of characteristic zero contains a subfield isomorphic to "
                         "Q — exactly Subfield.botEquivRat: the bottom subfield is "
                         "ring-equivalent to the rationals. The frozen rings-v1.2 absence "
                         "claim is falsified by the fields extraction scope.",
        "mathlib_realizations": [
            {"source": "mathlib", "node_id": "Subfield.botEquivRat", "role": "characterizes", "seed": False},
        ],
    },
}


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--fields", type=Path, default=Path("data/alignment/fields_v2/alignment.jsonl"))
    parser.add_argument("--out", type=Path, default=Path("data/alignment/fields_v2/alignment_union.jsonl"))
    args = parser.parse_args()

    sources = [
        ROOT / "data/alignment/v3.1/alignment.jsonl",
        ROOT / "data/alignment/rings_v1.2/alignment.jsonl",
        ROOT / args.fields if not args.fields.is_absolute() else args.fields,
    ]
    rows = {}
    order = []
    for path in sources:
        for row in load_jsonl(ROOT / path if not Path(path).is_absolute() else Path(path)):
            cid = row["judson_concept_id"]
            if cid in rows:
                raise SystemExit(f"duplicate concept id across alignments: {cid}")
            rows[cid] = row
            order.append(cid)

    # apply the overlay
    applied = []
    for cid, patch in OVERLAY.items():
        if cid not in rows:
            raise SystemExit(f"overlay concept missing from union: {cid}")
        row = rows[cid]
        for key, value in patch.items():
            row[key] = value
        row["union_overlay"] = "brief7_a2"
        applied.append(cid)

    out = ROOT / args.out if not args.out.is_absolute() else args.out
    out.parent.mkdir(parents=True, exist_ok=True)
    with open(out, "w", encoding="utf-8", newline="\n") as f:
        for cid in order:
            f.write(json.dumps(rows[cid], sort_keys=True) + "\n")
    print(f"union written: {len(order)} rows, overlay applied to {len(applied)}: {applied}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
