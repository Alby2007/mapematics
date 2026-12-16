"""Generate the Ernst-to-mathlib alignment (Brief 5 Part C).

Merges the hand-authored tables (ernst_table*.py) with the mechanical policy
for problem-derived result concepts:

- Problems whose statements are computations on specific objects ("find",
  "compute", "draw", explicit small groups) get label 'none' with the standard
  computational-exercise evidence. This is an honest absence: mathlib does not
  raise individual computations to named declarations.
- Problems that state GENERAL mathematical facts are hand-assigned in the
  PROBLEM_OVERRIDES table below.
- Example/auto concepts not otherwise covered get 'none' with the example
  evidence.

Every concept gets exactly one row. Output: data/alignment/ernst/alignment.jsonl
in the same row schema as the judson alignments (judson_concept_id key retained
for pipeline compatibility — it is the textbook concept id whatever the source).

Usage: PYTHONIOENCODING=utf-8 .venv/Scripts/python -m extract.alignment.gen_ernst_alignment
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extract/alignment"))

from ernst_table import DEFINITIONS, GROUP_THEOREMS  # noqa: E402
from ernst_table2 import GROUP_THEOREMS2  # noqa: E402
from ernst_table3 import GROUP_THEOREMS3, RING_THEOREMS  # noqa: E402
from ernst_table4 import GROUP_THEOREMS4  # noqa: E402

TABLE = {}
for t in (DEFINITIONS, GROUP_THEOREMS, GROUP_THEOREMS2, GROUP_THEOREMS3, GROUP_THEOREMS4, RING_THEOREMS):
    overlap = set(TABLE) & set(t)
    assert not overlap, f"table overlap: {overlap}"
    TABLE.update(t)

# problems that state general mathematical facts (hand-assigned), rather than computations
PROBLEM_OVERRIDES = {
    "subgroups_isomorphisms-problem-n-z": ("exact", [("Int.subgroup_cyclic", "states")], 0.85,
        "even integers form a subgroup of Z — the nZ subgroup structure is Int.subgroup_cyclic adjacent", None),
    "subgroups_isomorphisms-problem-38": ("reformulated", [("zpowersHom", "characterizes")], 0.8,
        "Z isomorphic to 2Z — the infinite-cyclic structure isomorphism", None),
    "subgroups_isomorphisms-problem-15": ("none", [], 0.85,
        "converse-of-abelian-subgroup question — a refutation exercise, not a positive statement", None),
    "subgroups_isomorphisms-problem-14": ("none", [], 0.85,
        "R* not a subgroup of R — a negative exercise about operations, no mathlib counterpart", None),
    "intro_groups-problem-28": ("none", [], 0.85,
        "closure axiom redundancy — a metamathematical exercise about the definition, not a theorem", None),
    "intro_groups-problem-32": ("reformulated", [("mul_left_cancel", "characterizes")], 0.75,
        "R under multiplication fails cancellation — the positive content is the cancellation law's group constraint",
        None),
    "intro_groups-problem-33": ("reformulated", [("zpow_add", "states"), ("nsmul_add", "states")], 0.8,
        "exponent laws in additive notation — the additive versions nsmul_add etc. exist by to_additive",
        None),
    "intro_groups-problem-34": ("exact", [("mul_pow", "states")], 0.85,
        "(ab)^2 = a^2 b^2 in abelian groups — mul_pow/Commute family", None),
    "intro_groups-problem-42": ("none", [], 0.85,
        "reading inverses from tables — a representation exercise, not a mathematical statement", None),
    "intro_rings-problem-15": ("exact", [("RingHom.map_one", "states")], 0.85,
        "image of 1 is the identity of the image — mathlib's unital RingHom.map_one for the unital case; the onto subtlety is the non-unital gap",
        ["unity"]),
    "intro_rings-problem-5": ("none", [], 0.85,
        "why addition must be abelian — a motivation exercise about the definition's necessity, not a theorem", None),
    "intro_rings-problem-8": ("none", [], 0.85,
        "equation-solving comparison with groups — open-ended comparison exercise", None),
    "cosets_lagrange_normal-problem-18": ("none", [], 0.8,
        "normality is not transitive — exhibited in a specific group; a counterexample exercise, not a positive theorem",
        None),
    "cosets_lagrange_normal-problem-17": ("none", [], 0.8,
        "normality is not transitive in D4 — counterexample exercise", None),
    "products_quotients-problem-9": ("exact", [("Subgroup.prod", "states")], 0.8,
        "product of normal subgroups is normal — the Subgroup.prod construction carries normality", None),
    "products_quotients-problem-8": ("none", [], 0.8,
        "not every subgroup of a product is a product — counterexample exercise (diagonal subgroups)", None),
    "products_quotients-problem-21": ("none", [], 0.8,
        "converse of abelian-quotient false — counterexample exercise", None),
    "products_quotients-problem-23": ("none", [], 0.8,
        "converse of cyclic-quotient false — counterexample exercise", None),
    "products_quotients-problem-24": ("none", [], 0.8,
        "converse question — exercise", None),
    "homomorphisms-problem-2": ("exact", [("MonoidHom.fst", "states")], 0.85,
        "projection is a homomorphism — the product projection MonoidHom", None),
    "homomorphisms-problem-9": ("none", [], 0.85,
        "no nontrivial homs D3 to Z3 — a nonexistence exercise about specific groups", None),
    "homomorphisms-problem-10": ("none", [], 0.8,
        "differentiation as homomorphism — outside the algebra scope of mathlib's scoped modules here", None),
    "families-problem-17": ("none", [], 0.8,
        "non-cyclic group with all proper subgroups cyclic — existence exercise in specific groups", None),
    "families-problem-19": ("none", [], 0.8,
        "additive-notation rewrite exercise — not a mathematical statement beyond the theorems themselves", None),
    "families-problem-23": ("none", [], 0.8,
        "order-of-product question — a false-conjecture refutation exercise", None),
    "families-problem-24": ("none", [], 0.8,
        "converse question — exercise", None),
    "families-problem-43": ("none", [], 0.8,
        "disjointness necessity — counterexample exercise", None),
    "families-problem-63": ("none", [], 0.8,
        "parity conjecture exercise — open-ended", None),
}

COMPUTATIONAL_REASON = (
    "computational exercise on specific objects — mathlib does not raise individual "
    "computations to named declarations; the general machinery is aligned at the theorems"
)
EXAMPLE_REASON = "worked example, not a general mathematical statement — no mathlib realization"


def is_computational(concept: dict, stmt: str) -> bool:
    s = stmt.lower()
    markers = ("find ", "compute", "draw", "construct", "list all", "write down",
               "determine whether", "argue that", "show that $", "verify that",
               "justify that", "repeat the", "pick any")
    return any(m in s for m in markers)


def main() -> int:
    concepts = [json.loads(l) for l in open(ROOT / "data/concepts_ernst/ernst_concepts.jsonl", encoding="utf-8") if l.strip()]
    nodes = {n["id"]: n for n in (json.loads(l) for l in open(ROOT / "data/ernst_parsed/nodes.jsonl", encoding="utf-8") if l.strip())}
    mathlib_nodes = set()
    for l in open(ROOT / "data/mathlib_rings3/nodes.jsonl", encoding="utf-8"):
        if l.strip():
            mathlib_nodes.add(json.loads(l)["id"])

    lean_status = {}
    lean_path = ROOT / "data/alignment/ernst/lean_checks.jsonl"
    if lean_path.exists():
        for l in open(lean_path, encoding="utf-8"):
            if l.strip():
                r = json.loads(l)
                cid = r["concept_id"]
                # any failed part dominates; verified only if all parts verify
                prev = lean_status.get(cid)
                if r["status"] != "verified" or prev == r["status"] or prev is None:
                    lean_status[cid] = r["status"] if prev != "failed" else "failed"
        lean_status = {cid: ("verified" if s == "verified" else s) for cid, s in lean_status.items()}

    rows = []
    unassigned = []
    bad_refs = []
    stats = {"exact": 0, "reformulated": 0, "partial": 0, "more_general": 0, "more_specific": 0, "none": 0}
    for c in sorted(concepts, key=lambda x: x["id"]):
        cid = c["id"]
        if cid in TABLE or cid in PROBLEM_OVERRIDES:
            entry = TABLE.get(cid) or PROBLEM_OVERRIDES[cid]
            label, reals, conf, just, cm = entry
            for mid, role in reals:
                if mid not in mathlib_nodes:
                    bad_refs.append((cid, mid))
            row = {
                "judson_concept_id": cid,
                "label": label,
                "mathlib_realizations": [{"node_id": mid, "role": role, "seed": False, "source": "mathlib"} for mid, role in reals],
                "confidence": float(conf),
                "justification": just,
                "lean_verified": lean_status.get(cid, "not_applicable"),
                "typeclass_general": "False",
            }
            if cm:
                row["convention_mismatch"] = cm
        else:
            # mechanical policy
            rid = c["realizations"][0]["node_id"]
            n = nodes.get(rid, {})
            kind = n.get("kind", "?")
            stmt = n.get("statement") or c.get("description") or ""
            if kind == "example":
                label, conf, just = "none", 0.9, EXAMPLE_REASON
            elif kind == "problem" and is_computational(c, stmt):
                label, conf, just = "none", 0.85, COMPUTATIONAL_REASON
            elif kind == "problem":
                label, conf, just = "none", 0.7, "problem-exercise without a general statement assigned — default conservative none"
            else:
                unassigned.append(cid)
                continue
            row = {
                "judson_concept_id": cid,
                "label": label,
                "mathlib_realizations": [],
                "confidence": float(conf),
                "justification": just,
                "lean_verified": "not_applicable",
                "typeclass_general": "False",
            }
        stats[row["label"]] = stats.get(row["label"], 0) + 1
        rows.append(row)

    out_dir = ROOT / "data/alignment/ernst"
    out_dir.mkdir(parents=True, exist_ok=True)
    with open(out_dir / "alignment.jsonl", "w", encoding="utf-8", newline="\n") as fh:
        for row in rows:
            fh.write(json.dumps(row, ensure_ascii=False, sort_keys=True) + "\n")

    print(f"wrote {len(rows)} rows to data/alignment/ernst/alignment.jsonl")
    print("label distribution:", stats)
    print(f"unassigned non-problem concepts: {unassigned[:15]}{'...' if len(unassigned) > 15 else ''} ({len(unassigned)})")
    print(f"realization ids missing from inventory: {bad_refs[:8]}{'...' if len(bad_refs) > 8 else ''} ({len(bad_refs)})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
