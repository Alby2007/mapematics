"""Parse all 14 chapters (11 group + 3 ring) into data/judson_rings/.

The group-chapter records must be identical to the frozen Brief-1 parse;
the test suite checks that. Ring blocks continue the order indices, so
layer-2 candidates for ring blocks automatically include every group block —
the cross-discipline candidate requirement of Brief 4.
"""

from pathlib import Path

from .parse_pretext import parse

RING_CHAPTERS = [
    ("groups", "Groups"),
    ("cyclic", "Cyclic Groups"),
    ("permute", "Permutation Groups"),
    ("cosets", "Cosets and Lagrange's Theorem"),
    ("isomorph", "Isomorphisms"),
    ("normal", "Normal Subgroups and Factor Groups"),
    ("homomorph", "Homomorphisms"),
    ("matrix", "Groups of Symmetries"),
    ("struct", "The Structure of Groups"),
    ("actions", "Group Actions"),
    ("sylow", "The Sylow Theorems"),
    ("rings", "Rings"),
    ("poly", "Polynomials"),
    ("domains", "Integral Domains"),
]


def main() -> int:
    meta = parse(Path("sources/aata"), Path("data/judson_rings"), chapters=RING_CHAPTERS)
    print(meta)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
