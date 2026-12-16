"""Substitution audit for Lean checks (Brief 7 A3).

Extends the hypothesis audit from additions to SUBSTITUTIONS: flag any Lean
hypothesis that replaces a source condition with a different one, even an
equivalent one, unless the check also proves the equivalence.

Mechanical rule: a hypothesis is a substitution risk when
- it names a watchlist class/predicate — IsGalois, Normal, Algebra.IsSeparable,
  FiniteDimensional, IsDomain (the packaging classes that bundle source
  conditions), and
- the source conditions do not state that condition in the same vocabulary,
- and the check's own hypotheses do not include the conditions that would
  bridge it (e.g. IsSplittingField + Separable bridge IsGalois).

The audit is lexical and conservative: it flags for human review, it does not
decide. An entry is 'resolved' when the audit note documents either that the
check proves the bridge inside Lean (like galois-group-order-equals-degree
after the A3 fix) or that no substitution exists.
"""

from __future__ import annotations

WATCHLIST = ["IsGalois", "Normal", "Algebra.IsSeparable", "FiniteDimensional", "IsDomain"]

# bridge patterns: if the flag class is implied by other hypotheses present in
# the SAME check, the substitution is bridged inside Lean and not flagged.
BRIDGES = {
    "IsGalois": [("IsSplittingField", "Separable"), ("IsGalois",)],
    "Algebra.IsSeparable": [("IsSplittingField", "Separable"), ("Algebra.IsSeparable",)],
    "FiniteDimensional": [("IsSplittingField",), ("FiniteDimensional",)],
}


def substitution_flags(lean_hypotheses: list[str], source_conditions: list[str]) -> list[str]:
    """Return substitution-risk flags for a check's hypothesis list.

    lean_hypotheses / source_conditions are the audit's own vocabulary lists
    (as in HYPOTHESIS_AUDIT entries)."""
    flags = []
    joined_src = " ".join(source_conditions)
    joined_lean = " ".join(lean_hypotheses)
    for cls in WATCHLIST:
        present = any(cls in h for h in lean_hypotheses)
        if not present:
            continue
        # does the source state the same condition in the same vocabulary?
        src_words = cls.split(".")[-1].lower()
        if src_words.startswith("is"):
            src_words = src_words[2:]  # IsGalois -> 'galois' for source matching
        if src_words in joined_src.lower():
            continue
        # is the condition bridged by other hypotheses of the same check?
        # (a bridge pattern qualifies only when it supplies conditions beyond
        # the class itself — restating the class is not a bridge)
        bridged = False
        for pattern in BRIDGES.get(cls, []):
            if len(pattern) == 1 and pattern[0] == cls:
                continue
            if all(any(tok in h for h in lean_hypotheses) for tok in pattern):
                bridged = True
        if bridged:
            continue
        flags.append(f"substitution:{cls}")
    return sorted(set(flags))
