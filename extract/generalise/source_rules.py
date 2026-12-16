"""Brief 10 A4: source-inventory exclusion rule and triviality rule.

EXCLUSION RULE (written down here, frozen with the operators):
  A declaration is excluded from the generalisation source inventory if its
  name is compiler-generated rather than human-authored:
    - ends in `_proof_N` or `_eq_N` or `_simp_N` for numeral N
      (compiler-generated auxiliary proofs, equation lemmas, simp projections)
    - contains `match_N` or `_match` (pattern-match desugaring artifacts)
    - ends in `._injEq` or is an auto-generated instance-field projection
      of the form `<instance>.<field>` where the instance is itself auto-named
  Rationale: these declarations restate the axioms or definition equations of
  their parent structure; weakening them produces trivial restatements, as the
  Brief 9 Con.subgroup._proof_* episode demonstrated.

TRIVIALITY RULE:
  A generalisation_proved result whose proof is a direct application of one
  or two existing lemmas or structure fields on the weakened types is
  labelled `trivial`. The proof body and the lemmas it uses must be recorded
  in the outcome row so the rule is checkable.
"""
import re

COMPILER_PATTERNS = [
    re.compile(r'\._proof_\d+$'),
    re.compile(r'\._eq_\d+$'),
    re.compile(r'\._simp_\d+$'),
    re.compile(r'match_\d+'),
    re.compile(r'\._match\b'),
    re.compile(r'\._injEq\b'),
    re.compile(r'\._sizeOf_spec\b'),
    re.compile(r'\._unary\b'),
    re.compile(r'\._binary\b'),
]


def is_compiler_generated(name):
    """True if the declaration name is compiler-generated per the frozen rule."""
    return any(p.search(name) for p in COMPILER_PATTERNS)


def triviality_check(proof_body, lemmas_used):
    """Classify a proof: 'trivial' if it is a direct application of one or two
    lemmas/structure fields; otherwise 'substantive'. Returns (label, record)."""
    usable = [l for l in lemmas_used if l.strip()]
    body_lines = [l for l in proof_body.strip().splitlines() if l.strip() and not l.strip().startswith('--')]
    label = 'trivial' if len(usable) <= 2 and len(body_lines) <= 4 else 'substantive'
    return label, {'lemmas_used': usable, 'proof_lines': len(body_lines), 'label': label}
