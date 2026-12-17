# Brief 14 — findings: conjecture generation in finite groups (phase 2, part 1)

Date: 2026-04-26. Branch `master`. Freeze tags `brief-14-freeze-objects`, `brief-14-freeze-generators`.

**Headline.** The pipeline was built, frozen in two stages, calibrated and run end-to-end on
8,747 test groups up to order 2000. **Calibration fell short: 1 of the 4 required rediscoveries
was found in full form (Gustafson's 5/8, in *both* arms, as a survivor), one more in weaker form,
and two were not found — below the brief's 3-of-4 threshold. Per the brief, this is reported
before any candidates, and the candidate list must be treated as unreliable.** The funnel
composition analysis — the filtering quality itself — is the most informative output of the
brief: the frozen machinery passes large volumes of rearrangement junk and positive-constant
trivialities, and *that* is a result about automated conjecturing, exactly of the kind this
phase was designed to produce.

## 1. Calibration gate (reported first, per protocol)

| item | status | detail |
|---|---|---|
| 1. nonabelian ⇒ k/n ≤ 5/8 (Gustafson) | **found, both arms** | fitted at exactly c = 5/8 from training data alone; survives all 8,747 test groups and 34 stress groups. Present as a survivor in both arms (as `comm_prob > 5/8 ⇒ abelian` under various hypotheses) |
| 2. k = n iff abelian | weaker form | the grammar cannot express the biconditional nor the nonabelian direction; covered in weaker form by the same `comm_prob` implication family |
| 3. even order ⇒ number of involutions odd | **not found** | generation-coverage gap: `2 ∣ tau2` was generated only 3×/1× per arm, never under the bare `even_order` hypothesis. The blind hypothesis pool draws single booleans uniformly (P(even_order)=1/10 per slot), and the guided theorem-hypothesis pool does not contain `even_order` at all — the specific pairing the theorem needs essentially never co-occurs |
| 4. Frobenius m = 2 | **not found** | identical mathematical content to item 3 |
| 5. abelianization divisibility sanity | partially as expected | `a ∣ n` forms were killed as definitional per frozen T2; variants with non-`n` targets survived (rules-gap, see §4) |

**Score: 1 of 4 found + 1 weaker — below the required 3 of the first 4.**
Consequence per the brief: the candidate list is unreliable and is presented as such.
The failure is diagnostic, not just negative: items 3–4 require a *specific hypothesis*,
and both generation schemes undersample simple single-boolean hypotheses on divisibility
forms. A conjecture generator that can't say "for even-order groups" when it needs to
will miss exactly the class of theorems that matter in this area. This is a design-level
finding about generation/funnel interaction.

## 2. Data

- Training: all 7,012 groups of order ≤ 255, 31 invariants each, 108 hand-computed spot
  checks pass (`conjecture/validate_invariants.py`).
- Test: seeded order-stratified sample of 8,747 groups across 1,740 orders in 256–2000
  (excluding 512, 768, 1024, 1280, 1536 per protocol), frozen before generation
  (manifest in `data/groups/test_sample_manifest.json`), invariants fully computed.
- Stress: 34 named-family groups (S_n, A_n n ≤ 8, dihedral, dicyclic, quaternion, PSL(2,q),
  direct products), directly constructed.
- `aut_order`: computed for all 586 groups of order ≤ 64 (spot-verified: Aut(Q8)=24,
  Aut(S3)=6); NA elsewhere — a coverage gap. Conjectures involving `aut_order` therefore
  cannot gather test evidence and never survive the funnel; documented, not silently dropped.
- Junk-value policy (per the pos24 lesson): conditional invariants are empty/NA outside
  domain and excluded featurewise; the one exception `nil_class_zero_conv` is an explicitly
  named convention column, never used as a mathematical invariant.
- Computation failures: none in the final tables (order-1 trivial-group prime-divisor bug
  found and fixed before assembly, with the fix disclosed as a freeze-1 implementation
  erratum — the invariant *definitions* did not change).

## 3. The funnel (frozen order, both arms identical)

| stage | guided | blind |
|---|---|---|
| generated | 3000 (B 1800 / D 600 / I 600) | 3000 (same) |
| fitted valid-on-training | 1853 | 1712 |
| survived falsification (test + stress) | 1315 (71.0%) | 860 (50.2%) |
| survived triviality | (see composition, §4) | |
| survived redundancy | 1101 | 792 |

Falsification example for reproducibility: the first guided casualty fails at SmallGroup
(504, 608) — every falsified candidate carries its smallest counterexample ID in
`conjecture/funnel_<arm>.jsonl`.

The **survival rates are far higher than expected** for honest automated conjecturing —
which is precisely the filtering-failure signal the rest of this report analyzes.

## 4. Survivor composition — the real result

Mechanical classification of the survivors (labels recorded per-candidate in
`survivors_<arm>.jsonl`):

| class | guided | blind | what it is |
|---|---|---|---|
| m0 constant lower bound | 256 | 277 | `x ≥ 0·f + c` — the feature cancels out; mostly `sylow_max ≥ 1` style positivity trivialities that **the frozen triviality rules do not cover** (the rules kill upper bounds of counts by n — T1 — but nothing kills lower bounds by constants) |
| m0 constant upper bound | 168 | 87 | same, upper direction — includes the genuinely interesting constant case below |
| divisibility | 149 | 24 | heavily hyp-forced degenerates: e.g. `abelianization ∣ k` under abelian (both sides equal n — one-line), `exponent ∣ abelianization` under cyclic∩simple (prime-order scope only). The frozen T5 triviality checks apply to bounds, not divisibilities — a second rules gap |
| implication | 43 | 70 | mostly false-on-larger-orders items already killed; survivors include Gustafson plus small-order enumeration facts |
| genuine slope | 485 | 334 | mixed — see below |

Within the genuine-slope class, three strata:

1. **Rearrangement trivialities**: target-in-feature or feature-algebra rearrangements,
   e.g. `nil_class ≤ 1·(sylow_max·nil_class) + 0` — true because sylow_max ≥ 1, content-free.
   Target-in-feature affects 9/485 guided, 34/334 blind genuine-slope survivors. The grammar
   never forbade target-in-feature — a grammar-design finding (TxGraffiti-style generators
   presumably exclude it; the cost of not doing so is measurable here).
2. **Missed one-line trivialities**: e.g. `k ≥ z` (center elements are singleton classes),
   `z ≤ fitting_order` (Z(G) is nilpotent and normal, hence inside the Fitting subgroup —
   one line). True, valid, uninteresting; not covered by the frozen rules.
3. **Genuinely interesting valid statements**, e.g.:
   - `comm_prob ≥ abelianization/n` (i.e. k ≥ |G/G′|) — true by character theory
     (the number of linear characters equals |G/G′|, and k counts all irreducible
     characters). Known, but a real theorem shape, rediscovered end-to-end.
   - `psi_ratio ≤ 1` forms — the Amiri–Jafarian Amiri–Isaacs theorem (2009):
     ψ(G) < ψ(C_n) for non-cyclic G, with cyclic groups exactly the equality cases.
     The pipeline's touch counts correctly concentrate on cyclic groups. Literature
     search terms: "sum of element orders finite group psi(G) cyclic"; the sharp
     7/11 refinement is Herzog–Longobardi–Maj (2017, JPAA). **Known — tagged.**
   - Gustafson itself.

**The filtering-funnel verdict**: of ~1,900 survivors across both arms, the overwhelming
majority are positivity rearrangements, hyp-forced degenerates, or one-line trivialities
of classes the frozen rules did not anticipate. The brief's warning — "thousands of
plausible statements, few interesting ones" — is reproduced quantitatively in a new
domain, with the failure modes now mechanically classified. The frozen-rules gaps are
themselves the finding: positive-constant lower bounds, divisibility-side hypothesis
forcing, and target-in-feature rearrangements are the three dominant junk classes, and
none is hard to kill mechanically once seen — but killing them post-hoc would invalidate
the frozen run, so they are reported instead.

## 5. The pre-registered comparison

Primary (among fitted candidates, survival after falsification):

- guided 1315/1853 = 71.0%, blind 860/1712 = 50.2%
- one-sided Fisher, map-helps direction: **p = 3.5e-37**

Post-hoc controlled variants (clearly labelled post-hoc):

- excluding m0-constant-lower-bound survivors: guided 45.6% vs blind 30.1%, p = 7.8e-22
- excluding all m0-constant survivors: guided 36.5% vs blind 25.0%, p = 5.4e-14

Per-form decomposition:

- bounds: guided 62% vs blind 55% survival among fitted
- divisibilities: both arms ~92–96% — but guided *fits* 155/600 divisibilities on training
  vs blind only 26/600. The guided advantage is substantially at the **fitting** stage:
  atlas-paired invariants are far more often training-valid in the first place.
- implications: both arms ~17–20% — no difference; extreme-value fits mostly die on
  larger orders unless true.

**Interpretation, stated carefully.** A naive reading says the map helps, hugely. The
honest reading is narrower: the guided arm's invariant pairs are drawn from a corrected
but still-starved mapping concentrated on structurally-central invariants (center,
conjugacy classes, Sylow counts, subgroup counts). Those invariants participate in many
true relations; uniformly-random pairs mostly don't. So the guided edge is real *within
this grammar and invariant set* but is confounded with (a) the starvation concentration
itself and (b) the junk classes — positivity trivialities are easier to hit when your
targets are subgroup counts. The falsification-stage-only comparison is the least
confounded view, and it still shows a guided edge after composition controls. Whether
any of this survives a grammar that kills the junk classes is exactly the question a
phase-2-part-2 brief should preregister.

## 6. Calibration-context honesty notes

- The correction of `guided_mapping.yaml` (reviewer-caught, before any filtering) is
  documented in `docs/decisions.md` and `conjecture/absence_report.md`: absence claims
  for k/comm_prob/nilpotent were wrong; the corrected evidence graph uses v3 concept
  realizations plus 713,763 mathlib edges with a written hub-exclusion rule.
- The initial sparse-atlas generation was discarded unfiltered and unfiltered-before;
  both arms were regenerated from the corrected freeze. Both arms retain exactly equal
  budgets and frozen seeds.
- Gustafson's 5/8 falling out of a vectorized LP fit *exactly* — rather than some nearby
  value — is the strongest single piece of evidence that the machinery is correct.

## 7. Candidates

Per the calibration gate, the candidate list is unreliable. `conjecture/candidate_sheet.md`
carries the top survivors by touch number with composition-class labels;
`conjecture/candidates_for_review.md` is written for a mathematician, leads with the
calibration shortfall, and presents only the composition-filtered interesting items —
all as "candidate, pending expert review", none as new. The two items in the whole output
worth a mathematician's thirty seconds are the `k ≥ |G/G′|` survivor (almost certainly
known via character theory — the literature-check documents the search) and the
psi-ratio survivors (known — Amiri/Isaacs 2009, Herzog/Longobardi/Maj 2017).

## 8. Claims ledger additions

All conjecture outputs carry tags `survives-to-2000-sample`, `known`, or `candidate`
exactly per the brief; the word "new"/"novel"/"discovery" appears nowhere in machine
output (enforced by `tests/test_brief14.py`).

## 9. Time plan vs actual

Planned in `docs/decisions.md` at start of day; actuals: GAP+data ~3h (incl. the
smallgrp-library missing-package failure and the WSL background-process lesson),
freeze-2 correction cycle ~1.5h, compute ~2h wall (parallel), funnel+analysis ~1.5h.
Total roughly 8h — over the informal day budget but with all six definition-of-done
items either complete or explicitly documented as degraded (aut coverage; calibration
shortfall).

## 10. What phase 2 part 2 should preregister, given these findings

1. Kill the three mechanically-classified junk classes in the triviality rules —
   frozen in advance this time: positive-constant bounds, target-in-feature, divisibility
   hyp-forcing.
2. Fix the generation coverage gap for hypothesis-driven divisibility theorems (items 3–4).
3. Test whether the guided edge survives a junk-free funnel — the current significant
   p-values cannot answer that.
4. The calibration gate design works — it correctly flags this run as unreliable.
