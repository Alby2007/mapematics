# Brief 8 scoring results (independent)

Scored 2026-12-16 by Claude on Devin's frozen Brief 8 outputs (repo commit 6d73d56), against brief-7-expectations.md (with its Brief 8 additions).

## Process
Verified: dictionary freeze f81a146 (09:35) < generator pre-registration 25166fb < candidate freeze c4b1fe7 (10:10) < first D1 test files 35677ce (10:49). Tags present. Gates (elaboration with sorry) ran in the freeze commit, which the brief allows. Dictionary: 18 pairs, 10 Tier 1 (cross-author or proof-reuse evidence), 8 Tier 2. The evidence rule was followed this time.

## Retrodiction (the headline)
D1, exact? only, 102 candidates: 48 known (0.47), 3 circular. Tier 1 0.61 (31/51), Tier 2 0.31 (11/36). After D2, 19 more were found by the agent (repackagings exact? can't find, mostly existential-packaged constructions such as "exists an Ideal with membership iff f x = 0"); counting those, 67 known.
This matches the pre-registered expectation for Tier 1 (20 to 50%, actually 61%) and contradicts the expectation that Tier 2 would retrodict higher. But Devin's reading ("evidence and truth correlate") is confounded: Tier 1 is all group<->ring, where mathlib mirrors its API systematically; Tier 2 is field/linear algebra and includes generalisations rather than analogies (finite field -> finite ring, field -> division ring), which are riskier by nature. Discipline and pair type differ along with evidence.
Expected items that came back known: injective iff trivial kernel (via ker), ring iso symm/trans/ofBijective, kernel is an ideal, range is a subring, ideal comap/map, first isomorphism theorem for rings, maximal ideals exist. Matches items 1 to 8 of the expectations.

## Disproofs (4)
- t-fin-1 (units of a finite ring are cyclic; (ZMod 8)^x is Klein four): genuine, faithful. The finite field -> finite ring generalisation breaks.
- s-kernel-iso (surjective f: ker f = bot iff R isomorphic to S): genuine and the best result of the brief. The shift endomorphism of (N -> ZMod 2) is surjective with nonzero kernel, yet the rings are isomorphic (a non-Hopfian ring). The group analogue fails the same way.
- u-closure-induction: a disproof of a mistranslation. The "simplified non-dependent form" drops the induction hypotheses for the second argument, so it's false by construction. Should be ill_formed_after_test under D4.
- u-semiconj: also a mistranslation. The translation note claims "both halves exist separately in mathlib", but mathlib's SemiconjBy.mul_right / sub_right keep a fixed and combine two semiconjugations; nothing multiplies a, x and y by the same z. Should be ill_formed_after_test.
So 2 genuine analogy breaks, 2 mis-scored.

## proved_not_in_mathlib (6)
All are one- or two-step compositions; none is mathematically new (Devin says so for t-fin-3).
- t-fin-3 (finite domain has prime-power order): a direct dependency (finite domain is a field), exactly the red flag in the expectations. A real but trivial packaging gap.
- t-fld-4 (nonzero degree-0 polynomial over a division ring is a unit): the contrapositive of Polynomial.degree_pos_of_ne_zero_of_nonunit (DivisionRing), which D3 listed as the nearest neighbour. The honest finding: Polynomial.isUnit_iff_degree_eq_zero is stated only for Field (FieldDivision.lean, line 298) and looks generalisable to DivisionRing. A tiny but concrete mathlib generalisation opportunity.
- t-fiso-3, t-iso-4: trivial compositions of existing lemmas.
- s-normal-quotient-ring: the Lean statement ("an ideal is an additive subgroup") is much weaker than its natural-language claim (the additive group of the quotient ring is the quotient of additive groups). It's I.toAddSubgroup. Faithfulness failure; should be known/ill_formed.
- u-linearindependent-alghom: plausible small packaging gap; not checked further.

## Dimension cluster claim is wrong
Devin: "StrongRankCondition synthesizes only via Noetherian, absent even for ZMod 5" is a "real library gap". False: mathlib has `instance commRing_strongRankCondition` (Mathlib/LinearAlgebra/FreeModule/StrongRankCondition.lean, line 39) for every nontrivial commutative ring. The failure is an import-scope problem in the check files, not a mathlib boundary. t-dim-2 and t-dim-4 (open) and u-finrank-ext should be retested with that import.

## Ranking
Top 0.75 vs baseline 0.70 known rate: no separation (Devin's reading is right).

## Fields v3 review (review/alignment_sample_fields_v3.md, filled in)
32/40 (80%). 5 of the 8 errors repeat ones flagged in earlier reviews (Transcendental exists; relative vs absolute IsAlgebraic; AdjoinRoot.algEquivOfEq; splitting-field uniqueness via the internal Aux equivalence, still "verified"; LinearMap.ker claimed absent though it's a boundary node). The fixes from earlier reviews weren't carried into alignment v3 for these concepts. The sample also dropped the Judson and mathlib statement texts, and Lean status reverted to plain "verified".
