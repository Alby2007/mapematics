# Brief 9 independent scoring results

Reviewer: Claude Opus 5.5 (a different model from the one that did the work; not a human mathematician). Scored on 2026-12-16 against `holdout/brief-9-expectations.md`, which was written before any Brief 9 output existed. Repo state reviewed: `f3e7091` (tag `brief-9` and later commits), working tree clean.

## Headline

Brief 9 did its cleanup work well and produced an honest, readable report. The generalisation mining produced **no new mathematics**. The four claimed upstream gaps are restatements of the axioms of a congruence. The valid refutations are textbook facts. The map-guided vs blind comparison measures where the agent spent its time, not whether the map helps. One "key finding" in Part D (the Boolean algebra classification theorem is missing from mathlib) is false: the theorem is in mathlib, and it is in the project's own order extraction. This is the third time a "missing from mathlib" claim has turned out wrong (StrongRankCondition in Brief 8, Con kernel classes and Boolean classification here), so Brief 10 needs a mandatory search protocol before any absence claim.

The most useful results of the brief are methodological:

1. Weakening a typeclass binder cannot express the interesting analogy breaks. The quaternion root bound (holdout item 4) was generated and then rejected by the well-formedness gate, because `Polynomial.roots` is only defined over a commutative domain. The pipeline lost the best item in the list silently.
2. Effort allocation has to be pre-registered. Without it a guided vs blind comparison is meaningless.
3. Findings text drifts from the Lean files. The Part C table reports a probe as "holds" when the Lean file proves it fails.

## Part W: the technical report (`paper/report.md`, tag `report-v1`)

Good overall. Numbers cite files, Section 4 (negative results and corrections) is complete and fair, and the limitations section is honest about the reviewer being an AI. Fixes needed before anyone outside the project reads it:

- **Wrong book title.** Section 2 calls Ernst's book "*Linear Algebra*". It is *An Inquiry-Based Approach to Abstract Algebra*. Limitation 1 says the second author covers "group/ring and linear algebra"; check that against the Ernst extraction scope.
- **Title overclaims.** "machine-checked discovery" is not supported. Brief 7 was a null, and the two genuine Brief 8 breaks ((ZMod 8)ˣ is Klein four; a non-Hopfian ring) are known results that the pipeline rediscovered. Section 3.4 should say "known, rediscovered by the pipeline". Suggested title: "Mapping mathematics with an AI: extraction, alignment and machine-checked transfer testing".
- **Missing rows in 3.5.** The group theory alignment row shows "—" for overall precision. Add Brief 2 (68%) and Brief 3 (85% overall, 23/23 high confidence) from the earlier scoring files.
- **Style.** 23 em dashes. Alby's house style is no em dashes; replace them in `report.md` and regenerate the docx.

## Part A: cleanup

- **A1 (dimension retest): correct.** `lean/predictions_v2/retest/t-dim-2.lean` is sorry-free, and the three-case analysis (trivial base, trivial middle, both nontrivial) is right. The u-finrank-ext counterexample (ℤ[2√2] inside ℤ[√2], both free of rank 2) is right. The rank-nullity diagnosis (a missing instance, not a missing lemma) matches the mathlib TODO. Housekeeping: the old `lean/predictions_v2/agent/t-dim-2.lean` still contains a `sorry`; mark it superseded so nobody cites it.
- **A2/A3: match my Brief 8 review** (u-closure-induction and u-semiconj are ill_formed_after_test; s-normal-quotient-ring is unfaithful).
- **A5:** the order sample has the statement texts back, but mathlib statements show "(statement text unavailable)" for class nodes such as `PartialOrder`. Minor.

## Part B: generalisation mining

### Funnel

2,043 raw candidates, 366 after the volume cap, 112 passing the well-formedness gate (5.5%), 100 frozen (60 top and 40 baseline; the brief asked for about 80 and 40). Outcomes: 4 generalisation_proved, 5 refuted, 6 already_general, 69 open, 16 not_testable. Freeze order is correct (operators 19:30, candidates 20:19, first `exact?` result 21:33).

### The four upstream_gap claims: all rejected

All four come from `Con.subgroup._proof_1` and `_proof_3`. These are compiler-generated auxiliary lemmas inside the definition of `Con.subgroup`, not theorems anyone would generalise.

- `con_refl_monoid` (`c 1 1`) is reflexivity of a congruence, `c.refl 1`, true for any `Mul` type.
- `con_mul_closure_monoid` is `c.mul ha hb` followed by `one_mul`. That is the definition of a congruence.
- The four entries are two facts counted twice. The DivisionMonoid versions are implied by the Monoid versions, since every DivisionMonoid is a Monoid.
- B4's "still group-only in current master" is literally true and beside the point. The group restriction exists because `Con.subgroup` builds a `Subgroup`, which needs inverses. Nothing at monoid level is missing beyond a one-line definition.

**Verdict: 0 of 4 are generalisations worth a PR.** Do not open any. B4 should have caught these. In future, a generalisation whose proof is one or two existing axioms or API lemmas is "trivial", not "upstream_gap".

Also: the note on `Con.subgroup._proof_2` says inverse closure is "MATHEMATICALLY BLOCKED" at DivisionMonoid. That is unproved. "inv_mul_cancel is not an axiom" explains why the group proof doesn't transfer; it isn't a counterexample. Keep it as open.

### The five refutations: four valid

| candidate | verdict |
|---|---|
| QuotientGroup.Quotient.commGroup._proof_1, CommGroup to Group ("every subgroup is normal") | **valid**, holdout item 6. zpowers(swap 0 1) in Perm(Fin 3), sorry-free. |
| SubgroupClass.toCommGroup._proof_1 ("every subgroup is commutative") | valid but trivial (⊤ in S3). |
| isOfFinOrder_of_finite, finiteness dropped | valid but trivial (Multiplicative ℕ). |
| orderOf_dvd_natCard, Group to Monoid | **valid, but convention-dependent.** The counterexample uses orderOf 2 = 0 in ZMod 4 (2 has infinite order, so orderOf returns 0, and 0 does not divide 4). A counterexample that doesn't lean on the convention: in the multiplicative monoid of ZMod 3, orderOf 2 = 2 and 2 does not divide 3. Record both. |
| Ideal.Quotient.instRingQuotient, CommRing to Ring | **invalid.** Instance synthesis failing is not a counterexample, and the companion file `lean/generalise/refute/ref_quotient_commring.lean` contains a `sorry`. Reclassify as not_testable or ill_formed. The sibling candidate `Ideal.Quotient.commRing` has a correct paper counterexample (R/⊥ ≅ R for noncommutative R) but is unformalised, so it stays open. |

### Wedderburn handling: partly right

There is no false finite counterexample, so holdout item 8 passes. But mathlib has `littleWedderburn` (`Mathlib/RingTheory/LittleWedderburn.lean` line 168), an **instance** turning a finite division ring into a field. So "neither provable nor refutable without invoking Wedderburn" is wrong: invoking it is one line. The three "open, Wedderburn-documented" candidates are probably closable with `inferInstance`. The right label is "equivalent by Wedderburn, vacuous as a generalisation", not open and not already_general.

### B5: map-guided vs blind

The headline numbers reproduce from `final_outcomes.jsonl`: 9 of 20 testable guided candidates resolved against 6 of 64 blind. But the comparison doesn't measure the map:

| | guided | blind |
|---|---|---|
| attempted beyond `exact?`/aesop | 12 of 20 | 6 of 64 |
| resolved, given attempted | 9 of 12 | 6 of 6 |
| resolved by the uniform automated tier only (`exact?` hits) | 2 of 20 (10%) | 2 of 64 (3%), one-sided Fisher p = 0.24 |

- **Effort confound.** The agent worked on 60% of guided candidates and 9% of blind ones. Given an attempt, blind candidates resolved at least as often. The 4.8x ratio is the attempt ratio.
- **Quality of the guided resolutions.** Four of the nine are the trivial Con duplicates and one is the invalid quotient refutation.
- **Operator mix.** CommGroup to Group is 6 of 20 guided candidates but 4 of 64 blind, and it is the easiest operator to refute (S3 exists). All three CommGroup resolutions are guided.
- **The findings disagree with themselves.** The B5 table says 0.45 vs 0.094, the limitations say 0.15 vs 0.047, the text says "triple", and the completion report says 4.8x.

**Verdict: null.** On the only tier where both arms got equal treatment, there is no detectable difference. This is the "honest null" the holdout anticipated, not a positive result.

### Holdout items 1 to 8

| item | expected | result |
|---|---|---|
| 1. isUnit_iff_degree_eq_zero, Field to DivisionRing | generalisation_proved | **miss**: not in the source inventory |
| 2. Polynomial-over-Field lemmas weakening to IsDomain | several already_general | **miss**: no such operator direction |
| 3. Group to Monoid for inverse-free lemmas | high already_general | partial: one (ExponentExists), many still open |
| 4. Root bound fails for division rings (quaternions) | refuted | **miss, but instructive**: generated as `Polynomial.card_roots`, rejected by the gate because `roots` needs CommRing and IsDomain. Needs a statement-rewriting operator (roots as {x \| eval x p = 0}). |
| 5. CommRing to Ring for quotient/prime/maximal statements | refuted or needs two-sidedness | partial: correct paper counterexample unformalised; the "refuted" instance entry is invalid |
| 6. CommGroup to Group, every subgroup normal | refuted (S3) | **hit**, machine-verified |
| 7. Finite dropped from Lagrange-type statements; watch the Nat.card = 0 trap | refuted or degenerate | pass: valid finite-drop refutation, no degenerate "proofs". The orderOf = 0 convention is used in a refutation, flagged above. |
| 8. Wedderburn: no finite counterexample | no false counterexample | pass, with the labelling fix above |

Red flags: generalisation_proved results already in mathlib in substance, **triggered** (all four). Degenerate generalisations: not triggered. Unfaithful counterexamples: one (instRingQuotient). Map no better than blind: **triggered**, once the effort confound is removed.

## Part C: analogy-boundary map

- **Reporting error.** The findings table says "x^q = x, ZMod 6 (squarefree), q = 6: **holds**, exhaustive decide, consistent with the squarefree pattern". The Lean file `lean/boundaries/probe_finitefield_finitering.lean` proves the opposite: `¬ (∀ x : ZMod 6, x^6 = x)` (2^6 = 64 ≡ 4 mod 6), and `x^3 = x` holds instead. The Lean is right and the table is wrong. The true pattern: x^n = x for all x in ZMod n exactly when n is prime or a Carmichael number (Korselt's criterion; smallest Carmichael number 561). For squarefree n the correct exponent is λ(n) + 1. Fix the table and the "smallest counterexample" sentence (ZMod 4 is the smallest counterexample, but not because it is "the smallest non-squarefree ring": ZMod 6 is squarefree and fails too).
- **Coverage is thin.** The consolidation table rolls up old Brief 7 and 8 results. New probes cover one pair (finite field to finite ring) out of 19. The quaternions were in the frozen search space and never used.
- Holdout items 9 to 13: item 10 partly (unit cyclicity re-confirmed; "finite domain is a field" and "card is a prime power fails for ZMod 6" not probed). Items 9, 11 and 12 not probed. Item 13 (small counterexamples): ZMod 4, 6, 8 used; S3 used in Part B; Z2 x Z2, M2(ZMod 2), Z/2 as a Z-module and the quaternions unused.

## Part D: order theory

### Review sample (`review/alignment_sample_order.md`, filled)

**35 of 40 ok (87.5%)**, 3 wrong, 2 unsure (35/38 = 92% excluding unsure). Wrong: supremum mapped to sSup and infimum to sInf (both should be IsLUB/IsGLB; sSup only exists in complete lattices); Judson Theorem 3 missed its exact counterpart `Lattice.mk'`. Unsure: Lemma 4 labelled exact where mathlib is more general (IsAtomic in place of finite); "Boolean" labelled none although it is an extraction fragment of "Boolean function".

The sample is easy: 7 circuit-terminology "none" items and many definitional synonyms. The serious errors sit outside it.

### Out-of-sample errors (checked against the pinned mathlib and `data/mathlib_order/nodes.jsonl`)

- **The "key finding" is false.** Judson Theorem 7 (a finite Boolean algebra is isomorphic to the power set of its atoms) is `CompleteAtomicBooleanAlgebra.toSetOfIsAtom : α ≃o Set {a : α // IsAtom a}` in `Mathlib/Order/Atoms.lean` (about line 584). It is in the project's own order extraction. For the finite case, `Fintype.toCompleteAtomicBooleanAlgebra` (`Mathlib/Data/Fintype/Order.lean` line 137) turns any finite Boolean algebra into one, so the iso applies directly. `Mathlib/Order/Birkhoff.lean` also covers finite distributive lattices (`OrderIso.lowerSetSupIrred`). Correct label: more_general.
- **The corollary** (card = 2^n) follows from the iso plus `Fintype.card_set`. Not absent.
- **Lemma 2** (distinct atoms meet to zero) is `IsAtom.inf_eq_bot_of_ne`, `Mathlib/Order/Atoms.lean` line 235, in scope. The alignment says "no standalone lemma".
- With Theorem 3, that makes at least 4 of the 14 result-level concepts wrong. Result-level precision is about 70%, against about 95% for terms.

### Bridges

Not done ("correspondence-v3 integration deferred"). Holdout items 14 to 28 are unscored. Item 14 was reachable: `BooleanRing.toBooleanAlgebra` and 21 `AsBoolAlg` nodes are in the order extraction. The 5/18 vs 3/18 null comparison is too small to mean anything, as the findings already say.

## Process

Tests reported green (151). Freezes are in the right order. No PRs were opened and nothing was posted, as the brief required. Holdout files were not in the repo before this release.

## Scores at a glance

| part | score |
|---|---|
| W report | good; 4 fixes |
| A cleanup | correct |
| B upstream gaps | 0 of 4 |
| B refutations | 4 of 5 valid (1 non-trivial: S3 normality) |
| B5 map vs blind | null after the effort confound |
| B holdout items 1 to 8 | 1 hit, 2 partial, 2 pass, 3 miss |
| C boundary map | 1 of 5 holdout items, partly; 1 reporting error |
| D order sample | 35 of 40 (87.5%) |
| D key finding | false (toSetOfIsAtom exists) |
| D bridges | not done |
