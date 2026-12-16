# Findings 6 — cleanup, fields and Galois theory, correspondence bridges

Brief 6 had three parts: fix the quality problems the independent reviews
found (Part A), extend the atlas to fields, Galois theory and vector spaces
(Part B), and add a third kind of bridge — correspondences — plus the first
map-of-maths view (Parts C/D). Part B has only one source (Ernst does not
cover fields); **all single-source results here are labelled as such** and
carry no cross-author interpretation.

Blind checks (Brief 3 Part F) were skipped again: no `ANTHROPIC_API_KEY` in
the environment.

## Part A: what the reviews caught, and the repaired numbers

The three independent reviews are committed as the record:
`review/alignment_sample_ernst.claude.md` (30/40 right),
`review/alignment_sample_ernst_judson.claude.md` (17/30 right — the weakest
step), and `review/alignment_sample_ring.claude.md`. The repairs:

**A1 book-to-book v2.** Like-with-like matching enforced by construction
check: a result is matched to results and a definition to definitions;
cross-kind matches only where no same-kind counterpart exists, and then at
most `partial` — never `exact`. 16 exact cross-kind matches were in the v1
table, exactly the review's pattern. Inheritance is no longer a match: the
practice problems that inherited their parent theorem's match now carry
`builds_toward` links, each matched individually (almost all `none` — they
are computational practice). Coverage notes extended to book-to-book: shared
claims must be listed; no shared claim means `none`. Result: the canonical
layer dropped from 115 both-books concepts (97 exact) to **106 (76 exact)** —
the honest number after removing inflated matches.

**A2 Ernst mathlib v2.** All 10 review-flagged items fixed using the review
as a development set; coverage notes authored for every non-none Ernst result
row (they were missing entirely — a Brief 5 gap); label ceilings enforced
from the coverage (exact 129, partial 22, none 288). The placeholder check
now fails the build on `check`/`TODO`/`at assembly`/`verify`/`FIXME`/
`confirm`/`exact mathlib name` in any justification — it caught the 8
remaining placeholders at assembly time, all fixed.

**A3 Lean faithfulness.** The ring first-isomorphism check now uses
`RingHom.quotientKerEquivRange` with **no surjectivity hypothesis** — the v1
witness verified an easier statement than Ernst's. Witness files carry the
source statement in the comment (the generator bug: `ernst_statements()`
never iterated the witnesses). Every check in every source has a hypothesis
audit; flagged checks cannot be `verified_full` until resolved in a note.
Status vocabulary unified to `verified_full`/`verified_partial`/
`failed`/`not_formalised`/`not_applicable` across judson v3.1, rings v1.2,
ernst v2, fields v1 — enforced by test.

**E2 rerun on canonical v2, hop 1 and hop ≤ 3, each with its null:**

| edge set | hop 1 | null | hop ≤ 3 | null |
|---|---|---|---|---|
| consensus (80 edges) | **60.0%** | 3.0% (max 8.8%) | **60.0%** | 3.6% (max 11.3%) |
| judson-only (54) | 57.4% | 3.5% (max 13.0%) | 57.4% | 4.0% (max 11.1%) |
| ernst-only (136) | 18.4% | 2.2% (max 5.9%) | 19.1% | 2.4% (max 6.6%) |

Consensus edges rose from 73 (v1 matching) to **80** after the v2 repairs —
the stricter rules removed bad matches but the re-matching also found correct
same-kind counterparts the kind-blind pass had missed. The core Brief 5
result survives cleanup unchanged in shape: consensus edges are confirmed in
mathlib at 3× the rate of ernst-only edges, and every rate is far above its
null. Judson-only edges confirm at consensus rates — consistent with Ernst's
inquiry-based style leaving much of the shared structure implicit.

## Part B: fields, Galois theory, vector spaces

**Extraction.** Judson chapters vect (Vector Spaces), fields (Fields),
finite (Finite Fields), galois (Galois Theory — includes the insolvability
of the quintic) at the same pinned commit, parsed with byte-parity against
the frozen pipeline: 103 new theorem-like/example blocks, 67 statement-level
answer entries authored (36 examples excluded from edge extraction per
pipeline convention), 9 forward-reference violations fixed during authoring.
Final graph: 1,197 edges (rings build: 795).

**mathlib scope.** All of `Mathlib.FieldTheory` plus a bounded LinearAlgebra
slice (Basis, Dimension, Finrank, Span, LinearIndependent, FreeModule,
FiniteDimensional, Finsupp): measured at ~4,266 declarations = **0.24× the
existing baseline**, far under the brief's 3× gate (recorded in decisions.md).
Extraction: 58,904 raw declarations → 46,962 nodes, a strict superset of the
group/ring scope (all 28,676 baseline nodes present — group and ring
declarations are real nodes wherever the new ones depend on them, as the
brief required). Discipline tags: group 21,549 / ring 7,097 / field 3,043 /
linear algebra 1,836 / boundary 13,437.

**Concept layer.** 751 merged concepts: 667 covering Judson's 18 chapters +
84 standalone mathlib seeds. Discipline assignment is by the *defining*
realization's chapter; five cross-chapter concepts (frobenius-map,
linear-transformation, roots-of-unity, primitive-root-of-unity,
ring-characteristic) record all their disciplines.

**Alignment (single source).** 157 rows for the field/linear-algebra
concepts: exact 51, reformulated 21, more_general 4, partial 4, none 77
(the none rows are 36 worked examples plus genuinely unmapped content —
coding theory, constructibility, radical-solvability machinery — kept honest
per the brief's instruction to prefer `none` over a forced match). Coverage
notes for every non-none result row; ceilings enforced by the assembler.

**Lean checks: 15 of 15 verified, every one closing on the exact textbook
lemma** (one witness for the existential shape exact? cannot construct, one
witness for the splitting-field equivalence):

| concept | closes on |
|---|---|
| tower-law | `Module.finrank_mul_finrank` |
| fundamental-theorem-of-galois-theory (both directions) | `IsGalois.fixedField_fixingSubgroup`, `IntermediateField.fixingSubgroup_fixedField` |
| galois-group-order-equals-degree | `IsGalois.card_aut_eq_finrank` |
| primitive-element-theorem | `Field.exists_primitive_element` |
| finite-field-order | `FiniteField.card` (witness) |
| finite-field-multiplicative-cyclic | `isCyclic_subgroup_units` |
| finite-field-galois-group-cyclic | `FiniteField.instIsCyclicAlgEquivOfFinite` |
| finite-extensions-algebraic | `Algebra.IsAlgebraic.of_finite` |
| freshmans-dream | `add_pow_expChar_pow` |
| minimal-polynomial-existence (2 goals) | `minpoly.irreducible`, `minpoly.monic` |
| galois-extension-characterizations | `isGalois_iff` |
| separable-derivative-test | `Polynomial.separable_def` |
| splitting-field-uniqueness | `Polynomial.SplittingField.algEquivSplittingFieldAux` (witness) |

Statuses use the audited vocabulary: 10 verified_full, 5 verified_partial
(e.g. minimal-polynomial: the divisibility claim is not among the goals;
galois-characterizations: one of three equivalences). Every check carries a
hypothesis audit; three flags (IsGalois-vs-splitting-field packaging,
IsGalois-vs-normal-separable, Fintype-vs-Finite) are resolved in notes.
Three concepts are not_formalised with reasons (type-existence packaging of
Kronecker/finite-field-existence, the isomorphism-extension plumbing).

**Scoring (single source), all/conf85, with nulls:**

| metric | hop 1 | null | hop ≤ 3 | null |
|---|---|---|---|---|
| judson→mathlib, all (755 edges) | **43.6%** | 5.4% | **44.5%** | 7.2% |
| judson→mathlib, conf85 (432 edges) | **50.7%** | 4.9% | **52.1%** | 6.7% |
| mathlib→judson recovery, all | 14.9% | 1.9% | — | — |

The leanfull variant (edges whose source concept is verified_full) covers
only 15 edges — the verified population is concentrated in group theory —
13.3% vs null 0.0%, too small to read as anything but a consistency check.

Per-chapter confirmation (hop ≤ 3, with per-stratum nulls now embedded in the
scores file): vect 29.4% (null 0.0%), fields 14.3% (null 5.4%), finite 30.0%
(null 6.7%), galois 40.4% (null 8.5%). The fields chapter is the hardest —
exactly where the brief predicted, since mathlib's field theory is abstract
(intermediate fields, algebra maps, towers) where Judson is concrete.

**Review sample.** `review/alignment_sample_fields.md`: 40 items, stratified,
hash-pinned to the alignment (`1a6e8e16…`), verdicts blank, lean statements
and coverage claims included. Generated after the alignment was frozen.

## Part C: correspondence bridges

A correspondence translates one discipline's structures into another's. Two
independent signals, documented in decisions.md:

**Textbook signal — 2 candidates.** `field-isomorphism-extension-lemma` and
`transcendental-simple-extensions` (both isomorphism form, field×ring). The
sparsity is a *recall ceiling of the dependency extraction*, not of the form
classifier: FTGT's statement mentions subgroups explicitly, but the layer-2
extraction linked only the galois-specific concepts — conservative background
vocabulary is the same limitation E1 measures. Reported, not patched.

**mathlib signal — 840 candidates.** The key implementation decision:
discipline detection uses declarations *literally named in the printed type*,
not graph edges — the elaborated type's instance-implicit structure (fields
are rings are groups) inflated nearly every field-theory declaration to 3–4
disciplines in the first implementation, making the discipline count
meaningless. After the fix: 208 two-discipline and 6 three-discipline
candidates among the top entries, dominated by genuinely cross-disciplinary
content.

**Combined ranking — overlap of the two signals: zero.** The two textbook
candidates are not aligned to mathlib correspondence declarations. Reported
as-is.

Top 20 of the combined ranking (no right/wrong labels per the brief):

| # | declaration/concept | form | disciplines |
|---|---|---|---|
| 1 | FixedPoints.finrank_eq_card | inv-eq | F×G×L×R |
| 2 | IsGalois.of_separable_splitting_field_aux | inv-eq | F×G×L×R |
| 3 | IsGaloisGroup.card_eq_finrank | inv-eq | F×G×L×R |
| 4 | IsGaloisGroup.card_eq_finrank' | inv-eq | F×G×L×R |
| 5 | IsGaloisGroup.card_fixingSubgroup_eq_finrank | inv-eq | F×G×L×R |
| 6 | IsGaloisGroup.finrank_fixedPoints_eq_card_subgroup | inv-eq | F×G×L×R |
| 7 | finrank_of_isSplittingField_X_pow_sub_C | inv-eq | F×G×L×R |
| 8 | irreducible_X_pow_sub_C_of_root_adjoin_eq_top | inv-eq | F×G×L×R |
| 9 | isCyclic_tfae | inv-eq | F×G×L×R |
| 10 | Algebra.IsAlgebraic.finrank_mul_finrank | inv-eq | G×L×R |
| 11 | Algebra.IsAlgebraic.lift_rank_mul_lift_rank | inv-eq | G×L×R |
| 12 | Algebra.IsAlgebraic.rank_mul_rank | inv-eq | G×L×R |
| 13 | Basis.le_span'' | inv-eq | G×L×R |
| 14 | Basis.ofRankEqZero_apply | inv-eq | G×L×R |
| 15 | Field.lift_rank_mul_lift_insepDegree_of_isPurelyInseparable | inv-eq | F×G×L |
| 16 | Field.lift_rank_mul_lift_sepDegree_of_isSeparable | inv-eq | F×G×L |
| 17 | Field.rank_mul_insepDegree_of_isPurelyInseparable | inv-eq | F×G×L |
| 18 | Field.rank_mul_sepDegree_of_isSeparable | inv-eq | F×G×L |
| 19 | Field.sepDegree_eq_of_isPurelyInseparable_of_isSeparable | inv-eq | F×G×L |
| 20 | FiniteDimensional.nonempty_linearEquiv_iff_finrank_eq | inv-eq+equiv | G×L×R |

(F=field_theory, G=group_theory, L=linear_algebra, R=ring_theory;
inv-eq = equality of invariants, equiv = equivalence type.)

The substantive core is correct: entries 1–6 are the Galois-correspondence
invariant equalities (the cardinality of the group equals the dimension of
the fixed field/extension — the numeric content of the correspondence).
**Limitation, honestly:** the FTGT order-isomorphism itself
(`IsGalois.intermediateFieldEquivSubgroup`, the actual translation map)
ranks only 363rd — the disciplines-count ranking inherently favors invariant
equalities, whose types reference more machinery, over the order-iso whose
type names only IntermediateField/Subgroup/OrderDual. The ranking is the
documented one (disciplines count, then substantiveness proxies); making the
correspondence-shape itself part of substantiveness is future work, flagged
here rather than tuned silently.

## Part C: four-discipline dependencies and analogies

**Cross-discipline dependency counts and confirmation rates** (concept-level,
both relations combined; per-relation splits in
`data/scores/fields_v1/cross_discipline.json`; every rate has its null):

| pair | edges | hop 1 | null | hop ≤ 3 | null |
|---|---|---|---|---|---|
| field → group | 11 | 36.4% | 0.9% | 36.4% | 1.8% |
| field → ring | 25 | 16.0% | 2.0% | 16.0% | 2.6% |
| field → linear algebra | 9 | **0.0%** | 10.6% | **0.0%** | 13.3% |
| ring → group | 9 | 11.1% | 0.0% | 11.1% | 0.0% |
| linear algebra → group | 1 | 0.0% | 0.0% | 0.0% | 0.0% |
| group → ring | 0 | — | — | — | — |

Two genuine findings here:

1. **Field theory depends on linear algebra entirely in proofs.** 11
   node-level field→vect proof edges vs 0 statement edges — statements are
   phrased in degree language, proofs use bases and linear independence. A
   statement-only view structurally misses this dependency.

2. **The field→linear-algebra edges do not confirm in mathlib at all — 0%,
   below their own null (13.3%).** The textbook's proof pattern "choose a
   basis, count dimensions" has no counterpart in mathlib's field theory,
   which is built on the typeclass tower and finrank calculus rather than
   explicit basis arguments. Caveat: only 9 testable edges and the
   linear-algebra alignment population is thin, so this is a strong hint,
   not a measurement. Meanwhile field→group confirms at 36% — the Galois
   theory dependency IS mirrored in mathlib, heavily.

**Analogies — the A5 inclusion rule fired, and the combined ranking is
empty.** Both detectors pass their nulls (statement: top-30 mean 0.899 vs
null 0.649±0.009; mathlib: 0.741 vs null 0.434±0.038) but their top-100s
overlap in **zero pairs** (null95 = 1). By the pre-registered rule neither
joins the combined ranking. The mathlib detector's top is dominated by
shared proof-infrastructure (`Or.neg_resolve_left`, `InvolutiveNeg.neg_neg` —
logical lemmas the B1 exclusion list doesn't cover because they aren't
algebraic axioms), reported separately as experimental per the brief.

The statement detector's top-100 pair distribution: 73 group×ring (the known
mirrored pairs — isomorphism theorems, kernel, correspondence theorem), 25
field×ring, 1 field×group, 1 linear_algebra×ring. The new-discipline entries
are a mix of real analogies and echo: `matrix-proposition-1 ↔
vect-proposition-1` (0.806 — matrix algebra identities vs abstract vector
space axioms) and `basis-of-lattice ↔ basis-vector-space` (0.797) are real;
`rings-example-zp-field ↔ finite-field-characteristic` is largely the same
content restated across chapters, the single-author mirrored-wording caveat
from Brief 5 now applying within one book.

## Part D: the atlas view

`viewer/atlas.html` (served with the existing viewer): four discipline
clusters in fixed quadrants, three bridge types drawn differently — thin grey
arrows for dependencies (cross-discipline concept edges, evidence records
statement/proof relation and mathlib confirmation), dashed green for
analogies (statement-detector pairs, labelled as single-detector evidence
since the A5-combined ranking is empty), thick purple loops for
correspondences (a concept/declaration that itself bridges disciplines).
Every link clicks through to its evidence: both statements, mathlib
realizations, detector scores, which sources/signals support it. Mathlib-only
correspondence candidates (no aligned textbook concept) are listed via the
topbar button. Current content: 142 concepts, 78 dependencies, 60 analogies,
9 concept-anchored correspondences.

## Testing

- Frozen outputs reproduce byte-for-byte (existing suite, including the
  group-seed regeneration check added when parameterizing mathlib_seeds).
- New Brief-6 tests (28 in tests/test_brief6.py): like-with-like enforcement,
  no `exact` cross-kind matches, builds_toward never counted as a match,
  no placeholder text (both alignment builders and the assembled rows),
  hypothesis audits present for every check in every source with unresolved
  flags blocking verified_full, uniform lean status vocabulary, every rate
  in every new scores file carries a null (the scan exempts only the null
  model's own rates), detector inclusion fixtures, witness files carry
  source statements, sample hash pinned and verdicts blank, fields coverage
  enforcement, correspondence outputs sorted and spanning ≥ 2 disciplines,
  atlas carries all three bridge types with evidence on every link.
- The every-rate-gets-a-null rule required scorer changes: stratified nulls
  are now embedded per breakdown stratum, per relation, and per v1/v2
  variant (frozen outputs untouched; new files only).

## What is single-source here (repeated for emphasis)

Everything in Parts B–D except the group/ring substrate derives from Judson
alone. The confirmation rates measure Judson-to-mathlib agreement, not
textbook-independent structure. The cross-author replication of Brief 5 does
not extend to fields because Ernst stops at ring theory; a second fields
source is explicitly out of scope.
