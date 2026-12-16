# Math Atlas — Findings 7: Discovery

Brief 7 asks the real question: **can the map point at bridges nobody wrote
down?** Part A fixes what the Brief 6 independent review found; Part B
generates candidate predictions mechanically, freezes them with hashes before
any testing; Part C tests them in Lean.

## Part A: fixes from the Brief 6 review

### Review precision (A0)

Per-label precision of the two filled independent review samples
(`scripts/score_review.py`):

fields sample (40 items, 70% overall):

| label | ok | wrong | precision |
|---|---|---|---|
| exact | 14 | 8 | 0.64 |
| reformulated | 5 | 3 | 0.62 |
| more_general | 2 | 0 | 1.00 |
| partial | 1 | 1 | 0.50 |
| none | 6 | 0 | 1.00 |

book-to-book v2 sample (30 items, 97% overall): exact 12/12, reformulated
8/8, more_general 4/4, partial 4/5, none 1/1. The single wrong item
(products_quotients-theorem-23 ↔ groups-of-order-p2-abelian) was a partial
the reviewer judged unacceptable — the overlap is only the p² special case.

The blankness tests now check the generator's own output in a temp directory
rather than the committed, reviewer-filled files.

### A1: correspondence detector v2

Pre-registered formula (decisions.md, amended once before any run for the
property-transfer own-discipline clause). Three shapes detected:
invariant equalities, order-type correspondences, property transfers; junk
filter; family grouping of namespace/primed/lift variants before ranking.

First-run numbers: 1,183 candidates (124 junk-filtered), 1,046 families.
Shape distribution: invariant_equality 623, equivalence 258,
property_transfer 338, order_correspondence 6 (families can carry several
shapes).

**The reviewer's central complaint is fixed**: `IsGalois.intermediateFieldEquivSubgroup`
(the Fundamental Theorem of Galois Theory) moved from rank **363 in v1 to
rank 9 in v2**. The order-correspondence families at the top:

| rank | family | shapes |
|---|---|---|
| 9 | IsGalois.intermediateFieldEquivSubgroup | order_correspondence |
| 10 | Submodule.gi | order_correspondence |
| 270 | Field.Emb.Cardinal.filtration | order_correspondence |
| 271 | InfiniteGalois.galoisInsertionIntermediateFieldClosedSubgroup | order_correspondence |
| 272 | IsGalois.galoisInsertionIntermediateFieldSubgroup | order_correspondence |

Correspondence v2 top 20 by family:

| rank | family | score | shapes |
|---|---|---|---|
| 1 | IsGalois.card_fixingSubgroup_eq_rank | 59 | inv_eq |
| 2 | FixedPoints.rank_eq_card | 54 | inv_eq |
| 3 | IsGalois.card_eq_rank | 54 | inv_eq |
| 4 | IsGalois.rank_fixedPoints_eq_card_subgroup | 54 | inv_eq |
| 5 | irreducible_x_pow_sub_C_of_root_adjoin_eq_top | 54 | inv_eq |
| 6 | isCyclic_tfae | 54 | inv_eq |
| 7 | rank_of_isSplittingField_X_pow_sub_C | 54 | inv_eq |
| 8 | Module.rank_mul_rank | 51 | inv_eq |
| 9 | **IsGalois.intermediateFieldEquivSubgroup** | 49 | order_corr |
| 10 | Submodule.gi | 49 | order_corr |
| 11 | Algebra.IsAlgebraic.rank_mul_rank | 46 | inv_eq |
| 12 | Basis.le_span | 46 | inv_eq |
| 13 | Basis.ofRankEqZero_apply | 46 | inv_eq |
| 14 | Field.rank_mul_insepDegree_of_isPurelyInseparable | 46 | inv_eq |
| 15 | Field.rank_mul_lift_insepDegree_of_isPurelyInseparable | 46 | inv_eq |
| 16 | Field.rank_mul_lift_sepDegree_of_isSeparable | 46 | inv_eq |
| 17 | Field.rank_mul_sepDegree_of_isSeparable | 46 | inv_eq |
| 18 | Field.sepDegree_eq_of_isPurelyInseparable_of_isSeparable | 46 | inv_eq |
| 19 | FiniteDimensional.nonempty_linearEquiv_iff_rank_eq | 46 | inv_eq/equivalence |
| 20 | FiniteDimensional.nonempty_linearEquiv_of_rank_eq | 46 | inv_eq/equivalence |

Rows 1–7 are the Galois invariant equalities (Artin's theorem first, exactly
as the review asked), 8 the tower law; rows 9–10 the order correspondences;
11–20 dimension algebra: tower-law variants, the separable/inseparable
degree factorizations, basis cardinality comparisons, finite-dimensional
linear equivalences. The family grouping merged the primed/namespace twins
correctly; the residual duplication at rows 14–17 is the documented
lift_insepDegree/lift_sepDegree normalization gap.

Honest limitation, reported not fixed (the formula is frozen): the FTGT's
second declaration `IsGalois.normalAutEquivQuotient` — the normal-subgroup
quotient isomorphism — is a **group** isomorphism (`≃*`), not an order
isomorphism, so it lands in the `equivalence` shape (weight 15) at rank 636.
The review lumped it with the order-iso because it is part of the FTGT's
content; mechanically it is a different shape. Also, families 15–18 of the
top 20 are sepDegree/insepDegree tower factorizations whose `lift_` variants
do not fully merge — the frozen spec only normalizes `lift_rank`/`finrank`,
and `lift_insepDegree` keeps variants in separate families.

### A2: field and linear algebra alignment v2

157 rows (v1: exact 51 / reformulated 21 / more_general 4 / partial 4 /
none 77 → v2: **exact 53 / reformulated 24 / more_general 5 / partial 5 /
none 70**).

Rule-level fixes, driven by the 12-item development set:

1. **boundary-node rule extended** — `linear-transformation` (LinearMap),
   `primitive-root-of-unity` (IsPrimitiveRoot), `roots-of-unity`,
   `char-p-contains-zp` (Subfield.botEquivZMod), `char-zero-contains-rationals`
   corrected in the union overlay; absence-phrase list extended with
   "bounded slice", "no in-scope", stale-scope wording checked against the
   concept's discipline.
2. **relative vs absolute algebraic closure** — the three items now use
   `algebraicClosure F E` (the relative closure), not `AlgebraicClosure F`.
3. **evidence-required absences** — every absence phrase now needs a
   none-evidence entry; this check itself caught five **false absences the
   human review missed**: radical solvability is in mathlib in scope
   (`solvableByRad`, `isSolvable_gal_minpoly`, `gal_X_pow_sub_C_isSolvable`).
4. **narrowing lint** — coverage notes may not strengthen the source claim;
   caught the nonconstant→irreducible substitution in
   galois-group-order-equals-degree and reverted it.

### A3: Lean faithfulness

- **splitting-field-uniqueness** — was `verified_full` checking an internal
  implementation equivalence. Now checks the faithful shape — *any* splitting
  field L of f is algebra-isomorphic to the canonical `f.SplittingField` —
  **verified (25.5 s)** via `Polynomial.IsSplittingField.algEquiv`.
- **galois-group-order-equals-degree** — was verified with `IsGalois`
  substituted for Judson's hypotheses. Now states Judson's own hypotheses
  (splitting field of a separable — no-repeated-roots — polynomial) and the
  proof bridges to `IsGalois` inside Lean via
  `IsGalois.of_separable_splitting_field` — **verified (17.9 s)**.
- **tower-law** — gained Judson's missing second claim (K finite over F) —
  **verified (29.5 s)** via `Module.Finite.trans`.
- **substitution audit** — new module with the watchlist classes
  (IsGalois, Normal, Algebra.IsSeparable, FiniteDimensional, IsDomain) and
  bridge patterns; the fixture test confirms the old galois-order shape
  flags and the bridged shape does not.

### A4: small samples

New rule implemented: rates on n < 20 carry exact one-sided binomial
p-values against their nulls (tail by deviation direction) and
Clopper-Pearson 95% intervals, and get no interpretive claim. The rule
reproduces the reviewer's arithmetic (0/9 against 13.3% null → p = 0.276,
the review said ~29%).

**Recomputed cross-discipline numbers after A2** (either relation, v2 union):

| pair | n | hop1 | null | hop3 | null | annotation |
|---|---|---|---|---|---|---|
| field→group | 16 | 0.375 | 0.0125 | 0.375 | 0.0281 | n<20: p≈0 upper |
| field→linear algebra | 9 | 0.000 | 0.0611 | 0.000 | 0.0944 | n<20: **p=0.41 lower** — no interpretation |
| field→ring | 25 | 0.200 | 0.054 | 0.200 | 0.062 | n≥20, unannotated |
| ring→group | 9 | 0.111 | 0.0056 | 0.111 | 0.0056 | n<20: p=0.049 upper |

The Brief 6 headline — "field theory's use of linear algebra doesn't confirm
in mathlib" — **does not survive the small-sample rule**: 0 hits in 9 trials
happens under the null 41% of the time. The corrected statement is only
that the data are consistent both with absence and with the null; n=9 cannot
distinguish. Overall metric1 on the v2 union is unchanged in character:
43.8% hop-1 vs 4.0% null.

## Part B: predictions

### B1: the dictionary

58→170 pairs after design iteration documented in decisions.md (the
calibration, example exclusion, one-sided best-match rule), 86 translatable
to mathlib declaration pairs. Contents include the brief's canonical pairs:
`kernel ↔ ring-kernel` (MonoidHom.ker ↔ RingHom.ker, evidence 0.90),
`subgroup ↔ subring` (0.753), `quotient-group ↔ quotient-ring-exists`,
`center ↔ ring-center` (0.90), `maximal-ideal ↔ normal-subgroup` (0.83 —
a genuine role correspondence), homomorphism/isomorphism pairs. Honest
limitation: `group ↔ ring` scores 0.745, below the evidence bar — the
ambient class translation is absent, which is the single largest cause of
ill-formed transfer statements (documented, not tuned away).

### B2/B3: generators and the freeze

Generators as pre-registered. Output volumes: transfer 3,203 candidates;
structural 549 holes (189 with synthesizable statements); unification 7.
Frozen before any `lean/predictions/` file existed (commit a646ddd):

- `frozen_v1.jsonl` — 87 predictions (40+40+7), sha256 a7f274ee…
- `baseline_v1.jsonl` — 47 predictions (20+20+7), sha256 dda14b2d…

B4 audit at freeze: 27/87 frozen ill-formed, 19/47 baseline ill-formed —
all structural rows without synthesizable statements; they stay in the
lists and count as failures.

### What the transfer predictions look like

The top transfer candidate illustrates both the reach and the failure mode
of the mechanical map: `CommGroup.center_eq_top` (the center of a
commutative group is the whole group) translates through
`center ↔ ring-center` to `∀ {G} [CommGroup G], Subring.center G = ⊤` —
the true mathematical content ("the center of a commutative ring is the
whole ring") is visible, but the statement does not typecheck because the
missing `group ↔ ring` dictionary entry leaves the carrier with a group
instance where `Subring.center` needs a ring. Compile-time ill-formedness
of exactly this shape dominates the transfer outcomes below — the frozen
experiment measures precisely how far the mechanical translation reaches.

## Part C: outcomes

Both lists fully tested (exact? then aesop per the frozen budgets; the
disproof phase ran on the sole open prediction).

**Outcome table — frozen top list (87 predictions):**

| generator | known_in_mathlib | proved_not_in_mathlib | disproved | open | ill_formed |
|---|---|---|---|---|---|
| transfer (40) | 1 | 0 | 0 | 0 | 39 |
| structural (40) | 0 | 0 | 1 | 0 | 39 |
| unification (7) | 4* | 0 | 0 | 0 | 3 |
| total | 5 | 0 | 1 | 0 | 81 |

**Random baseline (47 predictions):**

| generator | known_in_mathlib | proved_not_in_mathlib | disproved | open | ill_formed |
|---|---|---|---|---|---|
| transfer (20) | 0 | 0 | 0 | 0 | 20 |
| structural (20) | 0 | 0 | 0 | 0 | 20 |
| unification (7) | 4* | 0 | 0 | 0 | 3 |

(\*) the unification `known_in_mathlib` rows are **vacuous as prediction
tests**: the frozen artifact is the verbatim type of the existing
declarations, and exact? closes it with the original declaration itself
(e.g. `Irreducible.of_map` proves the instance statement of
`Irreducible.of_map`). They verify the scaffolding, not the generalisation
prediction; the generalisation existence question is not mechanizable by
exact?/automation and no agent-phase generalisation was found. Counted
honestly they are opens with verified instances. Note also the unification
baseline overlaps the top list necessarily — only 7 candidates exist.

**The substantive results:**

1. **transfer-t19 — known_in_mathlib.** The transfer engine took the
   field/ring-theory result *if f divides f′·g then every root of f is a
   root of g* and correctly predicted the ring-side statement; exact? closed
   it with `Polynomial.isRoot_of_isRoot_of_dvd_derivative_mul`. The map
   predicted real mathematics — and it was already in mathlib, which is
   exactly what a working discovery pipeline should mostly produce.

2. **structural-t20 — disproved, the one false analogue.** The structural
   hole `algebraically-closed ↔ field` synthesized *every element of every
   field is a square* — the translation of "in an algebraically closed field
   every element is a square" with the IsAlgClosed hypothesis dropped by the
   mechanical substitution. Counterexample verified in Lean
   (`lean/predictions/agent/structural-t20_disproof.lean`): **2 is not a
   square in ZMod 3**, closed by `decide`. The disproof marks precisely
   where the mechanical analogy breaks: it cannot see hypotheses, only head
   declarations.

**The dominant outcome is ill-formedness — and that is the finding.**

81/87 frozen predictions (93%) never produced a testable statement. The
breakdown of the elaboration failures is the quantitative measure of how far
the mechanical map reaches:

- 33 instance-synthesis failures — `Subring.center G` under `[CommGroup G]`:
  the missing `group ↔ ring` ambient-class translation (it scored 0.745 in
  the evidence, just under the calibrated 0.75 bar) means transferred
  statements keep the source discipline's class on a carrier the target
  discipline's structures cannot use. This single missing dictionary entry
  accounts for a plurality of all failures.
- arity/sort mismatches (`Polynomial.X` applied as a function, `Subgroup α`
  where `Set` expected) — textual substitution cannot see implicit-argument
  structure.
- duplicate-binder artifacts (`[Field k] [Field k]`) — cosmetic but
  diagnostic of the substitution's blindness to the existing context.
- 3 unification rows ill-formed because the extraction's pretty types
  contain the omission token `⋯` — the statements were truncated at
  extraction time, a data-quality limitation independent of the generators.

**What the top-vs-baseline comparison says:** the ranking shows weak positive
signal within noise — transfer top-list 1/40 known vs baseline 0/20, but the
samples are tiny and dominated by ill-formedness in both. The honest summary:
the ranking cannot be evaluated at this yield; the bottleneck is upstream,
in translation mechanics. The next iteration's highest-value fix is
unambiguous: ambient-class translation (or equivalently, mining the target
declaration's usage instances) would convert the largest ill-formed class
into testable statements. This is recorded in decisions.md as the primary
informed refinement for any future v2 freeze — no v2 was run in this brief.

**Agent proof phase:** vacuous — no prediction survived exact?/automation
into the open state except structural-t20, which was disproved instead.
`open` is an honest outcome per the brief; the phase budget was never needed.

## Part D: atlas and review sample

- atlas: predictions render as the fourth link type (dotted), coloured by
  outcome — green known_in_mathlib, blue proved_not_in_mathlib, red
  disproved, grey ill-formed.
- `review/alignment_sample_fields_v2.md`: 40 items, zero overlap with the
  first sample (verified mechanically), verdicts blank, hash-pinned to the
  v2 alignment — awaiting the independent reviewer like its predecessors.

