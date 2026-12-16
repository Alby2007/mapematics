"""Tag mathlib union-graph nodes/edges with four disciplines (Brief 6).

Extends tag_disciplines.py to the ExtractFields.lean scope: group theory,
ring theory, field theory (all of Mathlib.FieldTheory), and linear algebra
(the bounded slice: Basis, Dimension, Finrank, Span, LinearIndependent,
FreeModule, FiniteDimensional, Finsupp). The predicate sets mirror
lean/MathAtlas/ExtractFields.lean exactly; keep them in sync.

Usage: python -m extract.mathlib.tag_disciplines_fields [--data data/mathlib_fields1]
"""

import argparse
import json
from pathlib import Path

EXTRA_SCOPE_MODULES = [
    "Mathlib.Algebra.CharZero.AddMonoidHom",
    "Mathlib.Algebra.GroupWithZero.Subgroup",
    "Mathlib.Algebra.Order.Group.Subgroup",
    "Mathlib.Algebra.Ring.Subgroup",
    "Mathlib.Algebra.Star.MonoidHom",
]


def group_module(s: str) -> bool:
    return (
        s == "Mathlib.GroupTheory" or s.startswith("Mathlib.GroupTheory.")
        or s == "Mathlib.Algebra.Group" or s.startswith("Mathlib.Algebra.Group.")
        or s in EXTRA_SCOPE_MODULES
    )


def ring_module(s: str) -> bool:
    return (
        s == "Mathlib.Algebra.Ring" or s.startswith("Mathlib.Algebra.Ring.")
        or s == "Mathlib.RingTheory.Ideal" or s.startswith("Mathlib.RingTheory.Ideal.")
        or s == "Mathlib.RingTheory.PrincipalIdealDomain"
        or s == "Mathlib.RingTheory.UniqueFactorizationDomain" or s.startswith("Mathlib.RingTheory.UniqueFactorizationDomain.")
        or s == "Mathlib.Algebra.EuclideanDomain" or s.startswith("Mathlib.Algebra.EuclideanDomain.")
        or s == "Mathlib.Algebra.Polynomial.Basic"
        or s == "Mathlib.Algebra.Polynomial.Div"
        or s == "Mathlib.Algebra.Polynomial.Roots"
        or s == "Mathlib.Algebra.Polynomial.Degree" or s.startswith("Mathlib.Algebra.Polynomial.Degree.")
        or s == "Mathlib.RingTheory.Polynomial" or s.startswith("Mathlib.RingTheory.Polynomial.")
        or s == "Mathlib.Algebra.Polynomial.FieldDivision"
    )


def field_module(s: str) -> bool:
    return s == "Mathlib.FieldTheory" or s.startswith("Mathlib.FieldTheory.")


def linear_algebra_module(s: str) -> bool:
    for prefix in (
        "Mathlib.LinearAlgebra.Basis",
        "Mathlib.LinearAlgebra.Dimension",
        "Mathlib.LinearAlgebra.Finrank",
        "Mathlib.LinearAlgebra.Span",
        "Mathlib.LinearAlgebra.LinearIndependent",
        "Mathlib.LinearAlgebra.FreeModule",
        "Mathlib.LinearAlgebra.FiniteDimensional",
        "Mathlib.LinearAlgebra.Finsupp",
    ):
        if s == prefix or s.startswith(prefix + "."):
            return True
    return False


def discipline_for(module: str) -> str:
    # precedence matters: the scope trees are disjoint in practice, but the
    # group scope is checked first as in the frozen tagger.
    if group_module(module):
        return "group_theory"
    if ring_module(module):
        return "ring_theory"
    if field_module(module):
        return "field_theory"
    if linear_algebra_module(module):
        return "linear_algebra"
    return "boundary"


def load_jsonl(path):
    return [json.loads(l) for l in open(path, encoding="utf-8") if l.strip()]


def write_jsonl(path, rows):
    with open(path, "w", encoding="utf-8", newline="\n") as fh:
        for row in rows:
            fh.write(json.dumps(row, ensure_ascii=False, sort_keys=True) + "\n")


def main(argv=None) -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--data", type=Path, default=Path("data/mathlib_fields1"))
    args = parser.parse_args(argv)

    nodes = load_jsonl(args.data / "nodes.jsonl")
    disc = {}
    stats = {"group_theory": 0, "ring_theory": 0, "field_theory": 0, "linear_algebra": 0, "boundary": 0}
    for row in nodes:
        module = (row.get("location") or {}).get("file", "")
        mod_dots = module.replace("/", ".").removesuffix(".lean")
        d = discipline_for(mod_dots) if row.get("source") == "mathlib" else "boundary"
        if row.get("tier") == "boundary":
            d = "boundary"
        row["discipline"] = d
        disc[row["id"]] = d
        stats[d] += 1
    write_jsonl(args.data / "nodes.jsonl", nodes)

    for edge_file in ("edges.jsonl", "edges.full.jsonl"):
        path = args.data / edge_file
        if not path.exists():
            continue
        edges = load_jsonl(path)
        cross = 0
        for row in edges:
            ds, dd = disc.get(row["src"], "boundary"), disc.get(row["dst"], "boundary")
            row["cross_discipline"] = bool(ds != dd and "boundary" not in (ds, dd))
            if row["cross_discipline"]:
                row["discipline_pair"] = sorted([ds, dd])
                cross += 1
        write_jsonl(path, edges)
        print(f"{edge_file}: {len(edges)} edges, {cross} cross-discipline")

    print("node disciplines:", stats)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
