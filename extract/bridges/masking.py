"""Field-vocabulary masking for cross-discipline analogy detection (Brief 4 E2.1).

The mask list is FIXED and documented here and in docs/decisions.md. Each rule
maps a field-specific word or phrase to a neutral placeholder shared by both
disciplines, so that statements playing the same role in group theory and ring
theory become literally similar texts.

Rules are regexes applied case-insensitively, longest-first so multi-word
phrases win over single words. Word boundaries enforced.
"""

from __future__ import annotations

import re

# (pattern, placeholder) — applied in order, case-insensitive, word-bounded.
# design principle: words that NAME the kind of structure vanish; words that
# name the ROLE an object plays are kept distinct per role (kernel stays kernel,
# quotient stays quotient) because those words are shared mathematical vocabulary
# in both fields already.
MASK_RULES: list[tuple[str, str]] = [
    # multi-word first
    (r"normal subgroups?", "specialsub"),
    (r"quotient groups?", "quotientobj"),
    (r"quotient rings?", "quotientobj"),
    (r"factor groups?", "quotientobj"),
    (r"factor rings?", "quotientobj"),
    (r"permutation groups?", "object"),
    (r"cyclic groups?", "object"),
    (r"abelian groups?", "object"),
    (r"commutative rings?", "object"),
    (r"integral domains?", "object"),
    (r"zero divisors?", "zerodiv"),
    (r"zero-divisors?", "zerodiv"),
    # single words
    (r"groups?", "object"),
    (r"rings?", "object"),
    (r"subgroups?", "subobject"),
    (r"subrings?", "subobject"),
    (r"ideals?", "specialsub"),
    (r"fields?", "fieldobj"),
    (r"domains?", "domainobj"),
    (r"cosets?", "cosetobj"),
    (r"permutations?", "permutationobj"),
    # element words are shared already, but "element of the group/ring" phrasing
    # survives the object mask correctly since group/ring vanish first.
]


def mask_text(text: str) -> str:
    out = text
    for pattern, placeholder in MASK_RULES:
        out = re.sub(r"\b" + pattern + r"\b", placeholder, out, flags=re.IGNORECASE)
    # collapse whitespace for stable comparison
    return re.sub(r"\s+", " ", out).strip().lower()


__all__ = ["MASK_RULES", "mask_text"]
