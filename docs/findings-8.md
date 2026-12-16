# Math Atlas — Brief 8 findings: Discovery, second attempt

Brief 8 reruns the discovery experiment with the defects Brief 7's review
exposed fixed by construction: a hand-written dictionary with explicit
mathlib-level translation maps, tier-segregated evidence rules, agent-written
semantic translations instead of token substitution, well-formedness and
circularity gates **before** the freeze, and retrodiction measured on **all**
candidates rather than only those that survived filtering.

Process artifacts:
- Freeze 1 (dictionary): commit `f81a146`, sha256 of dictionary.jsonl
  `12add2c690d4ce9c408e89e5100ce8804e219dd095ee8ab215c11f5651396981`
- Freeze 2 (candidates): commit `c4b1fe7`, sha256 candidates `aaf30e40dc17…`,
  top `916705794225…`, baseline `235ee9dc49b1…`
- Repo published at <https://github.com/Alby2007/mapematics> (Part 0), tags
  pushed at Part F: `group-theory-v3.1`, plus the brief-8 freeze tags (see
  the final section for the pushed hashes).

## Part 0 — publication

The pre-push history rewrite (authorized because nothing had been pushed)
removed three regenerable blobs over 100 MB from history; the data lives in
the private HF dataset `cybercatcatcher/mapematics-data` (revision
`163532a3c0d6134879c90cb2d310094bec4a985e`), manifest in `data/MANIFEST.md`.
Repo MIT-licensed with Judson (GFDL) and Ernst (CC BY-SA 4.0) credits in the
README. Pushed tags at Part 0: `group-theory-v3.1`.

## Part A — small fixes

### A1: correspondence detector v3

Property-transfer detection now fires for all four cases Brief 7 named:
`instIsCyclicUnitsOfFinite` (rank 770), `isCyclic_subgroup_units` (1033),
`ZMod.instField` (1225), `AdjoinRoot.instField` (658). Root causes were
layered: boundary instance statements were unextracted, module-table
resolution misclassified boundary modules, conclusion tokenization missed
the units argument, and the discipline-count scoring term inflated under the
broader resolution — fixed by splitting stable ranking inputs from enhanced
detection (pre-registered). Junk examples `Basis.le_span''` and
`Basis.ofRankEqZero_apply` are excluded; `Field.rank_mul` variants merged
from 7 families to 5. 1,225 families: 576 invariant-equality, 242
equivalence, 553 property-transfer, 6 order-correspondence. FTGT back at
rank 9 with the corrected scoring.

Top 20 families: Galois cardinality tower (`IsGalois.card_fixingSubgroup…`,
`FixedPoints.rank_eq_card`, `IsGalois.card_eq_rank`), the `rank_mul`
multiplicativity cluster, FTGT at family rank 9, `Submodule.gi` (the Galois
connection), finite-field power/counting correspondences. Full list in the
v3 output file.

### A2: fields alignment v3

All six reviewer-identified corrections applied using the reviewer's own
named declarations (verified in extraction scope before use):
`mk_eq_mk_of_basis` (basis cardinality), `minpoly.degree_dvd` (corollary 2),
`FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic` (frobenius order),
`FixedPoints.toAlgAutMulEquiv` (galois corollary 3), `IsGalois.tfae`
(characterizations), `minpoly.equivAdjoin` (simple extension isomorphism).
Tower-law is no longer `verified_full` on the degree equation alone: goal 1
now carries Judson's finite-extension hypotheses and compiles with
`exact Module.finrank_mul_finrank F E K`. Review sample v3 generated last
(see below) for independent scoring of whether 85% improves.

## Part B — the frozen dictionary

18 pairs: 10 tier 1 (group↔ring, evidence-verified), 8 tier 2 (field/linear,
agent-justified, never pooled). Every pair carries the ambient structure
change and declaration-level substitution list hand-written at the mathlib
level; full text in `data/predictions_v2/dictionary.jsonl` and the
justifications in `extract/predictions_v2/translation_maps.py`. Design
amendments (documented in decisions.md before the freeze): layer membership
not required since textbooks don't cover the ring-side concepts; three
shared-declaration tier-2 pairs admitted because the ambient change makes
no-op translation impossible, with the circularity gate as backstop. The
injectivekernel candidate was dropped pre-freeze (theorem-level evidence, no
layer concepts). One honest evidence correction was made during verification:
normalsubgroup-ideal cites the proof-reuse pair `homomorph-theorem-1 ↔
ring-kernel-is-ideal` rather than a statement-channel pair that does not
exist in the top 200.


### The dictionary in full

| pair | tier | evidence | ambient change | key substitutions |
|---|---|---|---|---|
| `canonicalhom-canonicalhom` | 1 | proofreuse score 1.0 | (G : Type*) [Group G] → (R : Type*) [Ring R] | QuotientGroup.mk'→Ideal.Quotient.mk |
| `firstisomorphism-firstisomorphism` | 1 | proofreuse score 1.0 | (G : Type*) [Group G] → (R : Type*) [Ring R] | QuotientGroup.quotientKerEquivRange→RingHom.quotientKerEquivOfSurjective; MonoidHom.ker… |
| `group-ring` | 1 | cross_jg_er score 0.83 | (G : Type*) [Group G] → (R : Type*) [Ring R] | Group→Ring; MonoidHom→RingHom; MulEquiv→RingEquiv; Subgroup→Subring |
| `homomorphism-ringhomomorphism` | 1 | cross_jg_er score 0.881 | (G : Type*) [Group G] → (R : Type*) [Ring R] | MonoidHom→RingHom; MonoidHom.map_mul→RingHom.map_mul; MonoidHom.map_one→RingHom.map_one… |
| `isomorphism-ringisomorphism` | 1 | cross_eg_jr score 0.849 | (G : Type*) [Group G] → (R : Type*) [Ring R] | MulEquiv→RingEquiv; MulEquiv.symm→RingEquiv.symm; MulEquiv.trans→RingEquiv.trans |
| `kernel-ringkernel` | 1 | cross_jg_er score 0.885 | (G : Type*) [Group G] → (R : Type*) [Ring R] | MonoidHom.ker→RingHom.ker; MonoidHom.mem_ker→RingHom.mem_ker |
| `normalsubgroup-ideal` | 1 | proofreuse score 1.0 | (G : Type*) [Group G] → (R : Type*) [Ring R] | Subgroup.Normal→Ideal; Subgroup.normal_ker→RingHom.ker |
| `quotientgroup-quotientring` | 1 | proofreuse score 0.927 | (G : Type*) [Group G] → (R : Type*) [Ring R] | QuotientGroup.Quotient.group→Ideal.Quotient.instRingQuotient; QuotientGroup.mk'→Ideal.Q… |
| `subgroup-subring` | 1 | cross_jg_er score 0.823 | (G : Type*) [Group G] → (R : Type*) [Ring R] | Subgroup→Subring; Subgroup.closure→Subring.closure; Subgroup.mem_closure→Subring.mem_cl… |
| `units-ringunit` | 1 | cross_jg_er score 0.824 | (G : Type*) [Group G] → (R : Type*) [Ring R] | Units→IsUnit; Units.instGroup→IsUnit |
| `dimension-rank` | 2 | — | (V : Type*) [AddCommGroup V] [Module F V] [Field F] → (M : Type*) [AddCommGroup M] [Module R M] [Ring R] | Module.finrank F→Module.finrank R; Module.rank F→Module.rank R; Module.Basis→Module.Basis |
| `field-divisionring` | 2 | — | (F : Type*) [Field F] → (D : Type*) [DivisionRing D] | Field→DivisionRing |
| `finitefield-finitering` | 2 | — | (F : Type*) [Field F] [Fintype F] → (R : Type*) [Ring R] [Finite R] | Field→Ring; Fintype→Finite |
| `fractionfield-localization` | 2 | — | (R : Type*) [CommRing R] [IsDomain R] → (R : Type*) [CommRing R] (M : Submonoid R) | FractionRing→Localization; nonZeroDivisors→Submonoid |
| `galoisgroup-algebraautomorphisms` | 2 | — | (F E : Type*) [Field F] [Field E] [Algebra F E] → (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] | AlgEquiv→AlgEquiv; Field→CommRing |
| `intermediatefield-subalgebra` | 2 | — | (F E : Type*) [Field F] [Field E] [Algebra F E] → (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] | IntermediateField→Subalgebra; Field→CommRing |
| `lineartransformation-endomorphism` | 2 | — | (V : Type*) [AddCommGroup V] [Module F V] [Field F] → (M : Type*) [AddCommGroup M] [Module R M] [Ring R] | LinearMap→LinearMap; Module.End F→Module.End R |
| `vectorspace-module` | 2 | — | (V : Type*) [AddCommGroup V] [Module F V] with [Field F] → (M : Type*) [AddCommGroup M] [Module R M] with [Ring R] | Module F→Module R; Field F→Ring R |

Full substitution lists, notes, and tier-2 justifications: `data/predictions_v2/dictionary.jsonl` and `extract/predictions_v2/translation_maps.py`.

## Pre-freeze attrition

Authored: 104 candidates (87 transfer, 10 structural, 5 unification).
- Well-formedness: 104/104 elaborate with `sorry` after at most 2 attempts
  (none needed the third). Failures fixed along the way are documented in
  the translation notes — including two genuine mathematical obstructions:
  the zero map is not a unital ring homomorphism (t-ker-2), and
  noncommutative quotient rings need `[I.IsTwoSided]` (the quotients batch).
- Circularity: 2 rejected — t-uni-3 and t-lin-3 collapsed back into the
  source discipline (fields), i.e. they were not translations at all. Both
  rejections are themselves informative: unit-ness of nonzero elements is
  already a field statement, and eigenvalue content does not move off fields.

Freeze-2 composition: 102 candidates. Top list 55 rows (40 transfer with the
4-per-pair cap, 10 structural, all 5 unification). Baseline 20 transfer,
disjoint; structural baseline empty by arithmetic (all 10 structural
candidates are inside the top list since fewer than 20 exist); no
unification baseline (5 < 20, per the brief).

## Part D — outcomes

### D1 retrodiction (exact? alone, all 102 candidates)

| tier / generator | n | known | circular | not known | retro rate |
|---|---|---|---|---|---|
| tier 1 (cross-author) | 51 | 31 | 2 | 18 | **0.61** |
| tier 2 (agent-proposed) | 36 | 11 | 1 | 24 | **0.31** |
| structural/unification | 15 | 6 | 0 | 9 | 0.40 |
| transfer | 87 | 42 | 3 | 42 | 0.48 |
| structural | 10 | 5 | 0 | 5 | 0.50 |
| unification | 5 | 1 | 0 | 4 | 0.20 |
| **all** | 102 | 48 | 3 | 51 | **0.47** |

The exact? hits are not shallow: translations land on the declarations the
dictionary predicts — `RingHom.map_mul/one/neg/pow`, `RingHom.comp_assoc`,
`RingHom.mem_ker`, `Ideal.Quotient.mk_surjective`, `Ideal.mk_ker`,
`Subring.subset_closure`, `instIsCyclicUnitsOfFinite` (twice, including
t-fld-3 whose content is Wedderburn-backed at division-ring generality),
`IsGalois.card_aut_eq_finrank`, `Module.Finite.trans`,
`ZMod.instIsAddCyclic`. The dictionary's translation maps do land on real
maths, tier 1 dramatically more than tier 2 — the honest inversion of the
expected bias warning (tier 2 was supposed to retrodict *well* because the
agent knows the answers; instead the cross-author-evidenced pairs are the
strong ones, presumably because evidence and truth correlate).

The 3 circulars (t-grp-1, t-grp-2, t-vsm-2) are layered-defense catches the
pre-freeze gate missed: their translations reproduce the source content
verbatim because the source lemmas already live at structure-general level
(`pow_add`, `mul_assoc`, `Submodule.smul_mem` apply to rings as-is). They
are counted as circular, not known, per the brief.

### D2 final outcomes (top + baseline after agent/disproof phases)

Across **all 102 candidates** (D1 outcome unless the candidate was in the
top/baseline D2 phase):

| final outcome | count | notes |
|---|---|---|
| known_in_mathlib | 67 | 48 exact? + 19 agent exact-miss (repackaged single declarations) |
| not_known | 14 | all in neither-list (D2 covers top/baseline only, per the brief) |
| proved_not_in_mathlib | 6 | see the full list below |
| disproved | 4 | see the disproof section |
| open | 6 | all with documented analysis |
| circular | 3 | t-grp-1, t-grp-2, t-vsm-2 |
| proved_by_automation | 2 | aesop: t-sub-4, t-uni-5 |

exact? alone found 48; the agent phase showed 19 more are repackagings of
single mathlib declarations (existential witnesses, Nonempty/iff wrappers,
subtype massaging). The true "the maths exists" rate across all candidates
is therefore 67/102 = 0.66, with exact? capturing 72% of what exists.

#### Top vs baseline (does ranking help?)

| list | known | prov.-not-in | disproved | automation | open | circular | not known |
|---|---|---|---|---|---|---|---|
| top (55) | 41 (0.75) | 5 | 3 | 0 | 4 | 1 | 1 |
| baseline (20) | 14 (0.70) | 1 | 0 | 2 | 2 | 1 | 0 |

Ranking does **not** separate known-in-mathlib rates (0.75 vs 0.70, noise
apart). This is itself informative: the frozen ranking formula scored
structural plausibility (evidence, arity, tower-law-faithfulness), and what
the translation lands on is mostly determined by the dictionary pair, not
the source-theorem choice. The top list did concentrate the *interesting*
outcomes: all 4 disproofs and 5 of 6 compositions are in it.

### The six proved_not_in_mathlib candidates, in full

1. **t-fin-3** — *the cardinality of a finite domain is a prime power.*
   Proof (`lean/predictions_v2/agent/t-fin-3.lean`): compose
   `Finite.isField_of_domain` (finite domains are fields — the Wedderburn
   path is not needed here since commutativity is given) with
   `FiniteField.card'`, then reshape PNat/card coercions. A genuine
   two-ingredient composition. D3 nearest: p-group cardinality lemmas
   (`IsPGroup.nontrivial_iff_card`, similarity 0.22) — no close neighbor;
   the combined statement does not appear in the extraction scope. **This
   is the brief's strongest novelty candidate**: mathematically trivial for
   a human algebraist, but not present in mathlib as stated.
2. **t-fiso-3** — *a ring hom with trivial kernel that is surjective is a
   ring isomorphism.* Proof composes `RingHom.injective_iff_ker_eq_bot`
   with `RingEquiv.ofBijective`. D3 nearest: the
   `RingHom.quotientKerEquivOfSurjective` family — overlapping
   first-isomorphism machinery. Novelty low: a two-line recombination,
   though not a named declaration.
3. **t-fld-4** — *a nonzero constant polynomial over a division ring is a
   unit.* D3 nearest: `Polynomial.degree_pos_of_ne_zero_of_nonunit`
   (similarity 0.23) — **the contrapositive of the same content**; exact?
   missed the logical reformulation entirely. Near-duplicate in the strong
   sense; reported for independent review as such.
4. **t-iso-4** — *ring isomorphisms preserve 1 and map units to units with
   inverse transport.* Trivial-but-unnamed recombination of `map_one` and
   units coercion facts. D3 nearest: `IsUnit` arithmetic — no proximity.
5. **s-normal-quotient-ring** — *an ideal is an additive subgroup.*
   Near-vacuous structural fact (proof constructs the subgroup directly).
   Included for completeness; triviality flagged.
6. **u-linearindependent-alghom** — *linear independence of linear maps is
   preserved under the forgetful coercion to plain functions.* The
   unification generator's one non-vacuous success: the proof observes the
   coercion is itself an injective linear map and applies
   `LinearIndependent.map'`. D3 nearest: linearIndependent manipulation
   lemmas at similarity at most 0.17 — no close neighbor. Small but genuine.

### The four disproofs, grouped by the analogy they break

1. **t-fin-1** — finitefield-vs-finitering, cyclicity of units.
   *Claimed: units of a finite ring form a cyclic group.* False:
   `(ZMod 8)ˣ` is the Klein four group — every unit squares to 1
   (decide-verified) but the group has cardinality 4, so no element has
   order 4 (`lean/predictions_v2/agent/t-fin-1_disproof.lean`, no sorry).
   D4 faithfulness: the translation is faithful — generalizing field to
   ring *is* the dictionary pair's content; no hypothesis was lost in
   transit. The disproof is a genuine analogy break: **the cyclicity of
   units is exactly where finite fields stop behaving like finite rings.**
2. **s-kernel-iso** — structural generator (no dictionary pair).
   *Claimed: for surjective f, ker f is bottom iff some ring iso exists.*
   The backward direction is false: iso existence says nothing about the
   given hom. Machine-checked counterexample: the shift endomorphism of
   `ℕ → ZMod 2` is surjective with nontrivial kernel (the delta function
   at 0), yet the ring is trivially self-isomorphic
   (`s-kernel-iso_disproof.lean`).
3. **u-closure-induction** — unification generator.
   *Claimed: a two-variable closure induction principle with hypotheses
   only on the generating set.* False as stated: in the multiplicative
   monoid of ZMod 2 with s = {0}, the motive `x = 0 → y = 0` satisfies all
   four hypotheses but fails at (0, 1) (`u-closure_disproof.lean`).
   The unification guess was structurally too weak — induction must close
   over both arguments, not one.
4. **u-semiconj** — unification generator.
   *Claimed: semiconjugation is preserved under simultaneous right
   multiplication and subtraction.* False: counterexample in M2(ZMod 2)
   found by exhaustive enumeration (a = x = e22, y the lower-ones matrix,
   z = e12); subtraction does not preserve semiconjugation, every step
   decide-verified (`u-semiconj_disproof.lean`).

### The dimension cluster and the six open candidates

- **t-dim-1** — *finrank of a ring over itself is 1* (arbitrary rings).
  **False in general**: rings failing invariant basis number exist (the
  endomorphism ring of an infinite-dimensional space has R isomorphic to
  R squared as a self-module), and for them the finrank is not 1. The
  translation of the division-ring fact to arbitrary rings crosses the IBN
  boundary — but formalizing an IBN-failing ring in Lean is far beyond the
  budget. Reported open with this analysis rather than disproved.
- **t-dim-2** — *the tower law for finite free algebras over commutative
  rings.* The nontrivial case is literally `Module.finrank_mul_finrank`,
  but the instance it needs (`StrongRankCondition` for commutative rings)
  **does not exist in the pinned mathlib** — the only synthesis path is
  via Noetherian; even `ZMod 5` does not synthesize it. The degenerate
  subsingleton-ring case additionally lacks trivial-module API. Open: the
  mathematics is standard, the library boundary is the finding.
- **t-dim-4** — *rank-nullity for free modules over commutative rings.*
  The splitting proof needs projectivity machinery assembly beyond budget.
- **t-dim-5** — *span of a nonzero singleton in a free module over a domain
  has rank 1.* True via torsion-freeness; the torsion API surface defeated
  the time budget.
- **t-gal-2** — *algebra automorphism count bounded by rank.* Mathematically
  uncertain even before formalization (the disjunctive form with Nat.card
  degeneracies makes counterexamples delicate). Open.
- **u-finrank-ext** — *equal-rank nested free subalgebras are equal.*
  True for fields by dimension counting; the commutative-ring version
  depends on the missing rank-condition instances. Open.

(t-dim-3 of the same cluster was proved — an exact-miss on
`Module.Basis.indexEquiv`.)

## Part F — final publication record

Pushed to <https://github.com/Alby2007/mapematics>, no force-push anywhere:

| ref | commit |
|---|---|
| `master` / `brief-8` | `e19c7f6a2bf64ccc92f5857d9eebc775fcd1836a` |
| `brief-8-freeze-dictionary` | `f81a14655d92c3c918d341f088cc7a79863f74ad` |
| `brief-8-freeze-candidates` | `c4b1fe75652b091cb5d48048c2115b2febc466dc` |
| `group-theory-v3.1` (pre-existing) | `0bebe1b13eba023e9cdbaed90157df93c98d078c` |

Part-0 rechecks on the final history: no credential-pattern matches (the
only hits are the test file's own pattern literals), no blobs over 50 MB
in any commit, licences as recorded in Part 0. Freeze ordering on GitHub:
`f81a146` (dictionary, also its own tag) precedes `c4b1fe7` (candidates)
precedes the first `lean/predictions_v2/d1` test-file commit — verifiable
in the remote history as pushed.

## Notes

- Blind checks skipped again: no `ANTHROPIC_API_KEY` present.
- No force-push at any point; freeze commits appear on GitHub in original
  order with original hashes.
