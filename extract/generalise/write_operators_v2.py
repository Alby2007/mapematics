"""Brief 10 B1: write data/generalise_v2/operators.jsonl (freeze 1).

Keeps the Brief 9 typeclass-weakening and hypothesis-dropping operators and
adds the statement-rewriting operators. Each operator documents exactly what
it rewrites and why the rewrite is faithful.
"""
import json
import sys

sys.stdout.reconfigure(encoding='utf-8', errors='replace')

OPS = [
    # ---- carried over from Brief 9 (unchanged semantics) ----
    {'id': 'tc-field-to-divisionring', 'kind': 'typeclass_weakening',
     'replaces': ['Field'], 'with': ['DivisionRing'], 'note': 'one step down the algebraic hierarchy'},
    {'id': 'tc-field-to-commring-domain', 'kind': 'typeclass_weakening',
     'replaces': ['Field'], 'with': ['CommRing', 'IsDomain'], 'note': 'invertibility dropped, commutativity kept'},
    {'id': 'tc-divisionring-to-ring', 'kind': 'typeclass_weakening',
     'replaces': ['DivisionRing'], 'with': ['Ring'], 'note': 'invertibility dropped'},
    {'id': 'tc-commring-to-ring', 'kind': 'typeclass_weakening',
     'replaces': ['CommRing'], 'with': ['Ring'], 'note': 'commutativity dropped'},
    {'id': 'tc-isdomain-to-nozerodivisors', 'kind': 'typeclass_weakening',
     'replaces': ['IsDomain'], 'with': ['NoZeroDivisors'], 'note': 'domain hypotheses weakened'},
    {'id': 'tc-commgroup-to-group', 'kind': 'typeclass_weakening',
     'replaces': ['CommGroup'], 'with': ['Group'], 'note': 'commutativity dropped'},
    {'id': 'tc-group-to-monoid', 'kind': 'typeclass_weakening',
     'replaces': ['Group'], 'with': ['Monoid'], 'note': 'inverses dropped'},
    {'id': 'tc-group-to-divisionmonoid', 'kind': 'typeclass_weakening',
     'replaces': ['Group'], 'with': ['DivisionMonoid'], 'note': 'inverse axioms weakened to division monoid'},
    {'id': 'tc-finite-drop', 'kind': 'hypothesis_drop',
     'replaces': ['Finite|Fintype'], 'with': [], 'note': 'finiteness hypothesis removed'},

    # ---- new statement-rewriting operators (Brief 10) ----
    {'id': 'rw-roots-to-evalset', 'kind': 'statement_rewriting',
     'replaces_expr': 'p.roots (Multiset, requires CommRing + IsDomain)',
     'with_expr': 'the root set {x | p.eval x = 0} with Set.ncard / Set.encard / finiteness',
     'applies_to': 'polynomial statements mentioning .roots or card of roots',
     'faithfulness': ('over a commutative domain, the root set of p is exactly the support of '
                      'p.roots and its cardinality counting multiplicities is the roots multiset card; '
                      'the eval-set form is the more primitive notion and makes sense over any ring. '
                      'Rewrites: `p.roots.card <=` becomes `(Set.ncard {x | p.eval x = 0})` or the '
                      'multiplicity-free variant as recorded per candidate.'),
     'note': 'unblocks the quaternion root-bound candidate the v1 gate rejected'},
    {'id': 'rw-ideal-twosided', 'kind': 'statement_rewriting',
     'replaces_expr': 'Ideal R with [CommRing R]',
     'with_expr': 'Ideal R with [Ring R] and explicit [I.IsTwoSided] hypothesis where the statement uses quotients or multiplication of ideals',
     'applies_to': 'ideal-quotient, prime and maximal ideal statements over commutative rings',
     'faithfulness': ('in a commutative ring every ideal is two-sided, so adding the explicit hypothesis '
                      'is no loss; it is exactly the extra structure the noncommutative statement needs. '
                      'Pinned mathlib: Ideal.Quotient ring instance requires [I.IsTwoSided] '
                      '(Mathlib/RingTheory/Ideal/Quotient/Defs.lean, confirmed Brief 9).'),
     'note': 'two-sided form'},
    {'id': 'rw-ideal-left', 'kind': 'statement_rewriting',
     'replaces_expr': 'Ideal R with [CommRing R]',
     'with_expr': 'the same statement read with ideals as left ideals over [Ring R], no two-sidedness',
     'applies_to': 'ideal statements not requiring quotients',
     'faithfulness': ('mathlib Ideal R in a general ring is already a left ideal (two-sided carrier '
                      'with right closure where applicable); membership and lattice statements transfer '
                      'verbatim. Quotient statements are excluded from this operator.'),
     'note': 'left-ideal form, kept distinct from the two-sided operator'},
    {'id': 'rw-eval-sidedness', 'kind': 'statement_rewriting',
     'replaces_expr': 'Polynomial.eval x p over a commutative ring',
     'with_expr': 'separate left- and right-evaluation variants over a noncommutative ring',
     'applies_to': 'polynomial divisibility and root statements over noncommutative coefficient rings',
     'faithfulness': ('Polynomial.eval in mathlib places coefficients on the left of the powers of x; '
                      'over a commutative ring left and right evaluation agree, so generating both '
                      'variants is faithful: each is a genuine generalisation direction, and they may '
                      'differ in truth value over noncommutative coefficients (quaternion roots).'),
     'note': 'generates left/right candidate pairs'},
    {'id': 'tc-finite-drop-guarded', 'kind': 'hypothesis_drop',
     'replaces': ['Finite|Fintype'], 'with': [],
     'guard': ('tag the candidate card_degenerate_risk when the statement mentions Nat.card or '
               'Fintype.card; a proof that works only because Nat.card of an infinite type is 0 '
               'is labelled degenerate, not generalisation_proved'),
     'note': 'the orderOf/ZMod-4 episode is exactly the trap this guard names'},
]
# the unguarded tc-finite-drop stays for statements not mentioning card;
# the guarded variant is used when card appears. Mark the plain one accordingly.
for op in OPS:
    if op['id'] == 'tc-finite-drop':
        op['note'] = 'finiteness hypothesis removed; use tc-finite-drop-guarded when the statement mentions Nat.card/Fintype.card'

import os
os.makedirs('data/generalise_v2', exist_ok=True)
with open('data/generalise_v2/operators.jsonl', 'w', encoding='utf-8', newline='\n') as f:
    for op in OPS:
        f.write(json.dumps(op, ensure_ascii=False) + '\n')
print(f'operators v2 written: {len(OPS)} operators')
print('kinds:', sorted({op["kind"] for op in OPS}))
