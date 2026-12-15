"""Tag mathlib union-graph nodes and edges with disciplines (Brief 4).

Group scope reproduces lean/MathAtlas/Extract.lean's group prefixes exactly;
ring scope is everything else that was in-scope for the union extraction.
Nodes outside both (boundary nodes) are tagged 'boundary'.

Usage: python -m extract.mathlib.tag_disciplines [--data data/mathlib_rings]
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
    )


def discipline_for(module: str) -> str:
    if group_module(module):
        return "group_theory"
    if ring_module(module):
        return "ring_theory"
    return "boundary"


def load_jsonl(path):
    return [json.loads(l) for l in open(path, encoding="utf-8") if l.strip()]


def write_jsonl(path, rows):
    with open(path, "w", encoding="utf-8", newline="\n") as fh:
        for row in rows:
            fh.write(json.dumps(row, ensure_ascii=False, sort_keys=True) + "\n")


def main(argv=None) -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--data", type=Path, default=Path("data/mathlib_rings"))
    args = parser.parse_args(argv)

    nodes = load_jsonl(args.data / "nodes.jsonl")
    disc = {}
    stats = {"group_theory": 0, "ring_theory": 0, "boundary": 0}
    for row in nodes:
        module = (row.get("location") or {}).get("file", "")
        # files are paths like Mathlib/GroupTheory/... -> dot form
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
                cross += 1
        write_jsonl(path, edges)
        print(f"{edge_file}: {len(edges)} edges, {cross} cross-discipline")

    print("node disciplines:", stats)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
