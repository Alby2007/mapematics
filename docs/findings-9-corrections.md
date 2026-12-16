# Corrections to Brief 9 findings (Brief 10 Part A2)

This note corrects `docs/findings-9.md` following the independent review
(`review/independent_scoring/brief-9-scoring-results.md`). Findings-9 itself
is not edited, per the project rule; every rescore below lives in new
versioned artifacts, principally `data/generalise/final_outcomes_v2.jsonl`.

## 1. The four upstream_gap claims are withdrawn (rescored: trivial)

`Con.subgroup._proof_1` and `._proof_3` (group-to-monoid and
group-to-divisionmonoid, four rows) are rescored from
`generalisation_proved` to **`trivial`**. The reviewer is right: these are
`c.refl 1` and `c.mul`, the axioms of a congruence, harvested from
compiler-generated `_proof_N` auxiliary declarations inside the definition
of `Con.subgroup`, and counted twice because the DivisionMonoid versions
follow from the Monoid versions (every DivisionMonoid is a Monoid). The
proofs compile, but the results are not generalisations anyone would state,
and the accompanying `upstream_gap` claims are withdrawn. Nothing at monoid
level is missing beyond a one-line definition (search record A3-007); the
group restriction of `Con.subgroup` exists because it builds a `Subgroup`,
which needs inverses.

Process consequence: the source inventory rules (Brief 10 A4) now exclude
compiler-generated declarations, and a proof that is a direct application of
one or two existing lemmas or structure fields is labelled `trivial`, not
`generalisation_proved`.

## 2. The quotient-instance refutation is withdrawn (rescored: not_testable)

`Ideal.Quotient.instRingQuotient|tc-commring-to-ring` is rescored from
`refuted` to **`not_testable`**. An instance-synthesis failure is not a
counterexample, and the companion file
`lean/generalise/refute/ref_quotient_commring.lean` contains a `sorry`, so
it never constituted evidence. The sibling candidate
(`Ideal.Quotient.commRing`) has a correct paper counterexample (for a
noncommutative ring R, the quotient by the zero ideal is R again, which
need not be commutative) but it is unformalised, so that row stays open.

## 3. Con.subgroup._proof_2 stays open; the blocking language is withdrawn

The note "MATHEMATICALLY BLOCKED at DivisionMonoid" is withdrawn (the
absence-protocol record for the underlying kernel-class situation is A3-007).
"`inv_mul_cancel` is not an axiom of DivisionMonoid" explains why the group
proof does not transfer; it is not a counterexample to the weakened
statement, and no counterexample was produced. The row is `open`.

## 4. orderOf refutation kept, with the convention-free counterexample formalised

`orderOf_dvd_natCard|tc-group-to-monoid` stays **`refuted`**. The original
counterexample (orderOf 2 = 0 in the multiplicative monoid of ZMod 4, and
0 does not divide 4) relies on the `orderOf = 0` convention for elements of
infinite order. The convention-free counterexample is now machine-verified:
in the multiplicative monoid of ZMod 3, `orderOf 2 = 2` exactly
(`orderOf_eq_prime`, both sides decidable) and 2 does not divide
`Nat.card (ZMod 3) = 3`; `lean/generalise/agent/batch6_zmod3.lean` compiles
clean with no sorry. Lagrange divisibility genuinely fails at monoid level
either way; the second proof is the one to cite.

## 5. The Wedderburn family relabelled

Mathlib has `littleWedderburn` as an instance
(`Mathlib/RingTheory/LittleWedderburn.lean`): a finite division ring is a
field, and typeclass resolution applies it automatically. "Neither provable
nor refutable without invoking Wedderburn" was wrong: invoking it is one
line. Rows affected: `FiniteField.card`, `FiniteField.isSplittingField_of_card_eq`,
`FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic` (field-to-divisionring),
and the already_general row `FiniteField.frobeniusAlgEquivOfAlgebraic`.
The correct label for a weakening that carries finiteness hypotheses is
**`equivalent_by_wedderburn`**: true, because the weakened hypothesis class
is empty beyond fields, and therefore vacuous as a generalisation. See the
disposition table in `data/generalise/final_outcomes_v2.jsonl` for the
per-row labels.

## 6. B5 restated as a null

The Brief 9 headline "guided 45% vs blind 9.4%, a 4.8x advantage" is
withdrawn. The comparison measured where the agent spent its time, not the
map:

| | guided | blind |
|---|---|---|
| attempted beyond exact?/aesop | 12 of 20 | 6 of 64 |
| resolved, given attempted | 9 of 12 | 6 of 6 |
| resolved by the uniform automated tier (exact? hits) | 2 of 20 (10%) | 2 of 64 (3%) |

On the only tier where both arms received equal treatment the rates are
2/20 against 2/64, one-sided Fisher p = 0.24: a null. Additional confounds
the reviewer catalogued: four of the nine guided resolutions are the
trivial Con duplicates, one is the invalid quotient refutation, and the
operator mix was skewed (CommGroup-to-Group, the easiest operator to
refute, is 6/20 guided against 4/64 blind). The findings-9 internal
disagreement (0.45/0.094 in one table, 0.15/0.047 in the limitations,
"triple" in the text) is itself a symptom the A5 consistency checker now
exists to catch. The Brief 10 Part B v2 experiment pre-registers equal
effort per arm.

## 7. Part C: the ZMod 6 row is corrected

The findings-9 table reports "x^6 = x, ZMod 6 (squarefree), q = 6: holds".
The Lean file proves the opposite, and the Lean file is right:
`¬ (∀ x : ZMod 6, x^6 = x)` since `2^6 = 64 ≡ 4 (mod 6)`, while
`∀ x : ZMod 6, x^3 = x` holds (both machine-verified in
`lean/boundaries/probe_finitefield_finitering.lean`). Corrected row: the
transfer **fails** at the naive exponent even for squarefree n.

The true pattern is Korselt's criterion: `x^n = x` for all x in ZMod n
exactly when n is prime or a Carmichael number, and for squarefree n the
correct exponent is lambda(n) + 1. The smallest counterexample sentence is
also corrected: ZMod 4 is the smallest failure, but not because it is the
smallest non-squarefree ring; ZMod 6 is squarefree and fails too, so
squarefree-ness is not the right invariant at the naive exponent. The
Carmichael 561 case: see `data/boundaries/carmichael_note.md` for whether
`decide` handles ZMod 561 in reasonable time.

## 8. Housekeeping

`lean/predictions_v2/agent/t-dim-2.lean` (the pre-retest version, which
contains a sorry) now carries a header comment marking it superseded by
`lean/predictions_v2/retest/t-dim-2.lean`.

## 9. The order-alignment absence claims

The claims that Judson's Theorem 7 (finite Boolean algebra classification),
its cardinality corollary, Lemma 2 and Theorem 3 are absent from mathlib
are wrong; the theorems exist and several were in the project's own order
extraction. These are corrected through the absence-claim protocol of
Brief 10 A3 and order alignment v2: the search records are A3-001 through
A3-006 in `data/absence_claims.jsonl`; see `docs/findings-10.md` for the
summary.
