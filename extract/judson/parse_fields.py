"""Parse all 18 chapters (14 group/ring + 4 field-theory) into data/judson_fields/.

Brief 6 Part B. The 14 earlier chapters parse identically to the frozen
judson_rings parse (the parser is deterministic); the four new chapters
(vect, fields, finite, galois) extend the order indices so layer-2
candidates for field blocks include every earlier block — the
cross-discipline candidate requirement.
"""

from pathlib import Path

from .parse_pretext import parse

FIELD_CHAPTERS = [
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
    ("vect", "Vector Spaces"),
    ("fields", "Fields"),
    ("finite", "Finite Fields"),
    ("galois", "Galois Theory"),
]


def main() -> int:
    meta = parse(Path("sources/aata"), Path("data/judson_fields"), chapters=FIELD_CHAPTERS)
    print(meta)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
