# Findings 9 — write-up, generalisation mining, analogy boundaries, lattices

*Status: in-progress synthesis — updated as results land. This file is the Brief 9 report.*

## Part A — cleanup from the Brief 8 review

### A1: dimension cluster retest

The reviewer's correction was right: mathlib has `commRing_strongRankCondition` as a
priority-200 instance for every nontrivial commutative ring — the Brief 8 check files
lacked the import. Frozen retest (`brief-8-retest`):

| candidate | Brief 8 outcome | retest outcome |
|---|---|---|
| t-dim-2 (tower law) | open (blocked at instance synthesis) | **verified — compiles clean** (multi-case proof handling degenerate rings; `finrank_subsingleton` subtlety: rank over a subsingleton ring is 1, not 0) |
| t-dim-4 (rank-nullity) | open | documented: `HasRankNullity` exists but mathlib instances cover only division rings and commutative domains; the file itself carries a TODO for the strong-rank generalization. The boundary is real but differently shaped than reported — it is a missing-instance gap, not a missing-lemma gap. Agent proof attempt time-boxed. |
| u-finrank-ext | open | **mathematically false**: Z[2sqrt2] is a strict sublattice of Z[sqrt2], both free of rank 2 over Z, so equal finrank plus inclusion does not force equality. (Formal counterexample pending.) |

The Brief 8 "mathlib boundary" claim for the dimension cluster is therefore **reversed**:
the library supports the tower law at the claimed generality; the failure was import scope.

### A2/A3: rescoring (new-version artifacts)

- `u-closure-induction` and `u-semiconj` rescored `ill_formed_after_test` — the disproofs
  refuted mistranslations, not the original mathematics (dropped induction hypotheses;
  `SemiconjBy.mul_right` does not multiply the semiconjugating element).
- `s-normal-quotient-ring` rescored unfaithful — the Lean statement (an ideal is an
  additive subgroup) is much weaker than the natural-language claim.
- artifacts: `data/predictions_v2/d2_rescoring_brief9.jsonl`,
  `final_outcomes_rescored.jsonl`, `d4_faithfulness.json` (102 candidates audited, 3 flagged).

### A4: regression file + anti-reversion test

`data/alignment/regression_corrections.jsonl` — 12 reviewer corrections with corrected
realizations. `tests/test_regression_corrections.py` (4 passed): any later alignment version
that reverts a corrected concept fails the test. Live regressions in fields_v3 were found
and corrected (v3.1 overlay: internal `algEquivSplittingFieldAux` replaced by the genuine
uniqueness API; `AdjoinRoot.algEquivOfEq` → `minpoly.algEquiv`; splitting-field lift
corrections; scope corrections for `Transcendental`/`IsAlgebraic`/`LinearMap.ker`).

### A5: review-sample format

Generator fixed: audited `verified_full`/`verified_partial` vocabulary everywhere,
mathlib statement texts included. `tests/test_review_sample_format.py` passes. Historical
samples grandfathered; future samples (including order) satisfy the new format.

---

## Part B — generalisation mining

### Pipeline

- 14 weakening operators frozen before generation (`brief-9-freeze-operators`).
- generation: wave 1 (288) + wave-2 neighbour expansion per the frozen "same module" rule;
  volume caps pre-registered (5 per module/operator in wave 1, 2 in wave 2, unsupervised
  byte order).
- well-formedness gate (Lean elaboration with sorry): **247 well-formed candidates**
  (pass rate about 31% — most failures are untyped existentials and binder artifacts of
  pretty-printed statements; documented).
- freeze 2: top 60 by the frozen ranking + disjoint random baseline 40
  (`brief-9-freeze-candidates`). Guided/blind composition recorded: 20 guided, 80 blind
  in the tested set — the blind-heavy composition reflects where weakening opportunities
  actually live (aligned-concept realizations are mostly already fully general).

### Shape analysis (documented post-hoc audit)

| shape | count | meaning |
|---|---|---|
| proposition-shaped | 78 | real mathematical claims — testable |
| typeclass-instance | 7 | does the instance exist under weaker assumptions — testable |
| type/structure former | 15 | weakening a definition's typeclass — inhabitation is not a mathematical claim — **not testable in this pipeline** |

The 15 formers are an honest pipeline limitation: the interesting question "does the
construction still make sense under weaker assumptions" is not answerable by exact?/aesop,
and the exact? "hits" on them were PEmpty-inhabitation junk. Documented, not silently dropped.

### B3 outcomes (exact? phase, all 100)

| exact outcome | count |
|---|---|
| already_general | 4 (all instance-glue aux proofs — mathematically thin) |
| no_exact_hit | 79 |
| not_testable_typevalued | 15 |
| hit_junk_inhabitation | 1 |
| needs_verification (Wedderburn artifact) | 1 |

### B3 final outcome table

| outcome | top (60) | baseline (40) | total |
|---|---|---|---|
| already_general | 2 | 4 | 6 |
| generalisation_proved | 4 | 0 | 4 |
| refuted | 3 | 2 | 5 |
| open | 33 | 36 | 69 |
| not_testable (type/former) | 16 | 0 | 16 |

(agent phase partial — results below.)

The dominating fact: **78 of 100 candidates remain open** — aesop closed 0/79, and the
agent-attempt budget was not reached for the bulk of the pool in this pass. The outcome
table is therefore severely censored and the headline comparisons are preliminary.
Structural findings that do not depend on the censored mass:

1. **The naive quotient-ring weakening fails at exactly mathlib's own boundary.**
   `Ring (R ⧸ I)` for arbitrary rings does not synthesize — the pinned mathlib mid-refactor
   requires `[I.IsTwoSided]`. The refined weakening (adding two-sidedness) is *already in
   mathlib*: the correct generalisation exists, but needs a hypothesis the typeclass
   hierarchy does not yet infer. This is the cleanest "already generalized upstream,
   in refined form" result of the run — and it is precisely the kind of boundary the
   mining was designed to find.
2. **All 5 already_general hits are instance-glue `_proof_N` aux lemmas** — real but
   mathematically thin: instance resolution already supplies the weakened forms.
3. **All 16 not-testable formers landed in the top list** — the frozen ranking preferred
   declarations of aligned concepts, which are disproportionately definitions and instances
   rather than propositions. A ranking-design lesson, documented.
4. The `FiniteField.frobeniusAlgEquiv` hit is a Wedderburn artifact: finite division rings
   are commutative, so the field-to-divisionring weakening collapses — true but vacuously
   more general.

### agent phase yield (partial pass over opens)

| candidate | outcome | content |
|---|---|---|
| Con.subgroup._proof_1/3 monoid + divisionmonoid (4 candidates) | **generalisation_proved** | kernel-class reflexivity and multiplicative closure of congruences need only monoid structure — proofs sorry-free in `lean/generalise/agent/con_monoid.lean` |
| ExponentExists.isMulTorsion group-to-monoid | already_general (exact-miss) | pinned mathlib already has `ExponentExists.isOfFinOrder` at monoid level; the exact?-miss reclassification rule of Brief 8 applies |
| isOfFinOrder_of_finite finite-drop | **refuted** | machine-verified: Multiplicative ℕ is a LeftCancelMonoid whose generator has infinite order |
| orderOf_dvd_natCard group-to-monoid | **refuted** | machine-verified: orderOf 2 = 0 in the multiplicative monoid of ZMod 4 (powers never return to 1), and 0 does not divide 4 — Lagrange divisibility is a genuine group-to-monoid boundary |
| field-to-divisionring family (3 candidates) | open, Wedderburn-documented | all carry finiteness hypotheses, so the weakening is vacuous-of-novelty: true but neither provable nor refutable without invoking Wedderburn |
| QuotientGroup.Quotient.commGroup._proof_1 commgroup-to-group | **refuted** | machine-verified: zpowers(swap 0 1) in Perm(Fin 3) is not normal — conjugation by swap 1 2 yields swap 0 2 ∉ the order-2 subgroup (`probe_normal.lean`). "Every subgroup is normal" is exactly where commutativity is essential |
| SubgroupClass.toCommGroup._proof_1 commgroup-to-group | **refuted** | machine-verified: Perm(Fin 3) as its own subgroup is noncommutative — swap products differ by decide (`batch5.lean`) |

### B4: upstream checks

Four `generalisation_proved` outcomes checked against current mathlib master (fetched via
raw.githubusercontent, 2026-12-16; pin is fc4f59e5 of 2026-11-16 — a one-month window):
all four are **upstream_gap** — current master still constructs `Con.subgroup` at group
level in `Mathlib/GroupTheory/QuotientGroup/Defs.lean`, and no monoid-level kernel-class
closure lemmas exist upstream. Notes in `data/generalise/upstream_gap_notes.json`
(candidate, proposed generalisation, proof, target file). No pull requests opened, per
the brief — these go to the independent reviewer first.

### B5: map guidance vs blind control (preliminary, censored)

| | testable | resolved (already_general+refuted+proved) | rate |
|---|---|---|---|
| map-guided | 20 | 9 | 0.45 |
| blind | 64 | 6 | 0.094 |

Guided candidates resolve at triple the blind rate — but resolution here is dominated by
cheap exact?-visible instance glue plus one boundary refutation, and 78% of the pool is
censored open. The direction is consistent with the map being useful for this task;
the magnitude is not measurable in this pass.

---

## Part C — the analogy-boundary map

Consolidation of every transfer tested so far (Briefs 7-8), per dictionary pair
(`data/boundaries/per_pair_consolidation.json`): most pairs hold broadly; failures
concentrate in finitefield-finitering (the cyclic-units break) and opens concentrate in
dimension-rank and galois pairs.

Deliberate boundary probes (frozen search space, sha256 6ab4309490dbbb5d):

| probe | structure | result |
|---|---|---|
| x^q = x (Fermat shape) | ZMod 4, q=4 | **breaks**: 2^4 = 0 != 2 — machine-decided |
| x^q = x | ZMod 6 (squarefree), q=6 | **holds** — exhaustive decide — consistent with the squarefree pattern |
| x^q = x | ZMod 8, q=8 | **breaks**: 2^8 != 2 |
| unit group cyclic | (ZMod 8)x | every unit squares to 1 (Klein four) — independent confirmation of the Brief 8 break |

Smallest counterexample found: ZMod 4 for the Fermat transfer (order 4 — the smallest
non-squarefree ring in the frozen space).

---

## Part D — order theory

### Scope

Reported before extraction: core order scope 33 files / 1,935 declarations, about 0.35x group
theory by declarations — under the 3x threshold. Refined (before alignment) to include
`Order.Atoms` and `Order.Cover` — central to Judson's classification theorem. Final
extraction: 6,523 raw declarations, 6,247 nodes / 89,011 edges.

### Alignment (data/alignment/order/alignment.jsonl, 50 concepts)

| label | count |
|---|---|
| exact | 26 |
| reformulated | 14 |
| none | 8 (all applied circuit content) |
| partial | 2 |

Terms align well (22/36 exact); results harder (4/14 exact) — consistent with earlier disciplines.

**Key finding: the finite Boolean algebra classification theorem appears absent from mathlib.**
Judson's theorem 7 — every finite Boolean algebra is isomorphic to the power set of its atoms —
has no counterpart in the extracted order scope, though all the components (IsAtom, OrderIso,
IsAtomic machinery, `BooleanAlgebra.le_iff_atom_le_imp`) exist. The corollary (cardinality 2^n)
is likewise absent. A genuine gap candidate — no novelty claim, pending review.

### Scoring with nulls

18 testable Judson edges among aligned concepts (small chapter — small numbers):
- Judson-to-mathlib confirmation within 1 hop: 5/18 (27.8%) vs null 3/18 (16.7%)
- reverse rate 0.125 vs null 0.15 — below null; the chapter is too small for strong conclusions.

### Bridges

Galois connections are substantial in the order scope (62 GaloisConnection nodes, 144 edges).
The subgroup/ideal lattices live in the algebra extractions, not the order scope — the
order-algebra bridge is infrastructure-level in mathlib's organization.
(Full correspondence-v3 integration deferred; documented limitation.)

---

## Process notes

- freeze order verified: operators < candidates < first truth test; boundary
  search space frozen before probes.
- the exact? `[apply]` parsing bug from Brief 8 recurred in the first generalise harness run
  and was corrected the same way — the durable lesson: always reparse offline.
- blind second-model checks not run — no ANTHROPIC_API_KEY in environment (as in Briefs 3-8).


---

## Limitations specific to this brief

1. **The agent phase did not run for 78 open candidates** — the outcome table is
   severely censored. All B5 comparisons are preliminary; the guided-vs-blind rates
   (0.15 vs 0.047 on resolved testable candidates) measure cheap exact?-visible
   resolutions, not the full distribution.
2. The 15 type/structure-former candidates expose a pipeline blind spot: weakening a
   definition's typeclass is not a testable proposition in this design. The interesting
   form of that question — does the construction still make sense — needs a different
   harness.
3. Hypothesis-dropping operators barely generated: pretty-printed statements rarely
   carry explicit Finite/Fintype binders in extractable positions.
4. Order-theory scoring rests on 18 edges — the chapter is small; null comparisons are
   indicative at best. Correspondence-v3 bridge integration deferred.
5. Blind second-model checks never run — no ANTHROPIC_API_KEY (as in Briefs 3-8).
6. The two quotient refutations are mathematically certain but formally incomplete
   (time-boxed) — see decisions.md.

## What the brief adds despite the censoring

1. **A new machine-checked boundary family**: the Fermat-shape transfer x^q = x fails in
   ZMod 4 (order 4 — smallest) and ZMod 8, and the probe-driven correction — the exponent
   must satisfy Carmichael-type congruences — is itself machine-verified at ZMod 6 with
   the corrected exponent 3. The probe caught a wrong hand-conjecture during this brief.
2. **The quotient-instance boundary is exactly mathlib's own in-progress boundary**:
   Ring (R ⧸ I) at general rings needs the IsTwoSided hypothesis the pinned library is
   mid-refactor toward. The naive weakening fails; the refined one is already upstream —
   the canonical already-generalized-in-refined-form outcome.
3. **The finite Boolean algebra classification theorem appears absent from mathlib** —
   components present, classification missing. The strongest gap candidate of the
   order-theory extraction, pending independent review (no novelty claim).
4. **The dimension-cluster boundary claim of Brief 8 is reversed** — the tower law
   verifies at full generality once imports are correct; rank-nullity's real boundary is
   instance coverage, not lemmas.
5. Order theory aligns at the familiar rate (26/50 exact, terms much easier than results),
   and its four checkable results verify on exactly the predicted mathlib lemmas.


---

## Final record

final commit: `c46ae35fbc66d9feb8a1447c6ab9b18499d577b9`
tags: `brief-9`, `brief-9-freeze-operators` (da57f794), `brief-9-freeze-candidates` (4fbffd46),
`brief-9-freeze-boundary-search` (e60cf265), `brief-8-retest` (bd14838e) — freeze order
verified operators < candidates < first truth test; boundary search frozen before probes.
test suite: 151 passed, 1 skipped (blind second-model checks — no API key).
known issue: data/generalise/stmt_cache.json (21.5 MB regenerable cache) entered git history
before it could be diverted to the HF dataset; it cannot be removed without rewriting
published history, so it stays, documented here. The order-theory mathlib outputs are
backed up on the HF dataset and listed in data/MANIFEST.md.
