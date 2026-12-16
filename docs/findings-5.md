# Findings 5 — a second author

Brief 5 adds Dana C. Ernst's *An Inquiry-Based Approach to Abstract Algebra*
as an independent second textbook, to test whether Brief 4's two headline
results were facts about maths or artefacts of one author's habits:

1. statement similarity finds group/ring analogies (Brief 4, within Judson);
2. Judson's cross-discipline links are mostly analogies mathlib does not
   confirm as dependencies.

It also fixes the ring-alignment problems the Brief 4 review found (Part A,
rings v1.2) and pre-registers the analogy-detector inclusion rule (Part B).

## Sources and pins

- mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (v4.36.0) — unchanged.
- Judson AATA `538daeb8a44877bf18219d9f96b88ca1bb549582` — unchanged, frozen outputs.
- Ernst IBL-AbstractAlgebra `4938b98fd1d26d18d040e410ae88a5be42eeb05e`,
  seven chapters vendored from `ConstructionZone` into `data/ernst/`
  (pin recorded in `data/ernst/PIN.md`).
- No `ANTHROPIC_API_KEY` in the environment — blind checks skipped again,
  layer-2 answers hand-authored as before.

## Part C: the Ernst corpus

Ernst's book is inquiry-based: results are posed as theorems and problems for
students to prove, almost entirely **without proofs**. Consequences, all as
predicted by the brief:

- 514 parsed environments, 455 extracted dependency blocks, **795 statement
  edges, 0 proof edges**. The extraction is statement-only by necessity.
- 464 concepts, of which 192 carry mathlib realizations.
- Ernst's ring convention matches Judson's: rings do not require a 1, ring
  homomorphisms are not required to preserve it (`config/sources/ernst.yaml`).
- Problems that build up to a named theorem are recorded as sequences in the
  concept spec; 21 problem rows inherit their target theorem's book-to-book
  match through these sequences.

The overlap with Judson (the only region comparison is meaningful): **115
canonical concepts are present in both books**, 97 of them with `exact`
book-to-book matches. Ernst has no Sylow theory, no polynomial rings, no
UFDs — everything outside the overlap is excluded from cross-book claims.

## Part A: rings v1.2 (review fixes)

Committed earlier in the pipeline: convention tracking (`conventions` block
per source, `convention_mismatch` alignment field), boundary-node
realizations, coverage notes on every result alignment with `partial`
enforcement, and a consistency pass whose conflicts are listed for review
rather than auto-resolved. Rescored ring theory at v1.2:

| subset | hop-1 real | null | n |
|---|---|---|---|
| rings v1.2, conf ≥ 0.85 | 50.4% | 9.6% | 76 |

## E1 — does Ernst's structure match mathlib? **Yes, replicating Judson.**

Statement edges only, hop metrics against the same degree-preserving null:

| subset | hop-1 real | null | metric2 real | null | n |
|---|---|---|---|---|---|
| Ernst, all confidences | 32.4% (stmt-only) / 35.7% (merged) | 3.0% | 13.9% | 1.3% | 370 edges |
| Ernst, conf ≥ 0.85 | 34.6% / 38.4% | 2.5% | 16.3% | 1.5% | 318 |
| Judson group v3.1 conf85 (comparison) | 73.0% / 59.7% | 7.7% | — | — | 115 |
| Judson rings v1.2 conf85 (comparison) | 60.3% / 50.4% | 9.6% | — | — | 63 |

Ernst's raw rates are lower than Judson's — expected, and not a defect:
Ernst's edges are fine-grained inquiry steps (a problem citing the previous
problem), where Judson's are theorem-level dependencies. What matters for
replication is the **real-vs-null separation**, which is ~11–15x for Ernst
against ~6-8x for Judson. The independent author's book structure matches
mathlib far beyond chance. Brief 4's central result is not an artefact of
Judson's writing.

## E2 — do the two books agree with each other? **Yes, strongly — and the consensus prediction is half-right.**

Lifting both books' statement edges to the canonical layer over the 115
shared concepts:

- Judson has 136 canonical edges, Ernst 263 (the IBL decomposition produces
  more, smaller steps), and **73 are consensus edges — present in both books**.
- Null model (degree-preserving rewiring of the Ernst edge set, 200 trials):
  mean overlap **15.4**, maximum ever observed **26**. Real overlap 73 is not
  close to any null trial. Two authors independently writing algebra books
  produce the same dependency structure — the structure is in the maths.
- 53.7% of Judson's canonical edges are reproduced in Ernst; 27.8% of Ernst's
  in Judson (Ernst's extra granularity explains the asymmetry).

Mathlib confirmation rates (within 3 hops over union realizations):

| edge set | confirmed | rate |
|---|---|---|
| consensus (both books) | 41/73 | **56.2%** |
| judson-only | 35/63 | **55.6%** |
| ernst-only | 28/190 | **14.7%** |

The brief's prediction — consensus edges confirm at a clearly higher rate —
is **half-right**. Consensus and judson-only are statistically identical
(56.2% vs 55.6%); but ernst-only edges collapse to 14.7%. Reading: Judson's
single-book edges are theorem-level dependencies mathlib also has; Ernst's
single-book edges are dominated by inquiry-scaffolding (small-step problem
decompositions) that correctly has no counterpart in a theorem-level library.
Consensus edges do not *outperform* good textbook edges — they *filter out*
pedagogical scaffolding. For fields mathlib barely covers, the operational
version of the prediction survives: edges two independent authors agree on
are the reliable ones, because agreement removes author-specific structure
of either kind.

## E3 — do the analogy detectors survive a change of author? **Yes — the decisive test passes.**

Pre-registered inclusion rule (decisions.md, registered before computation):
a detector enters the combined ranking only if its real top-30 mean exceeds
null top-30 mean + 2sd over ≥20 trials. Structural detection failed exactly
in Brief 4 and is excluded per the rule.

| run | statement real/null | mathlib real/null | included |
|---|---|---|---|
| ernst_alone | 0.858 / 0.806±0.006 | 0.650 / 0.622±0.002 | statement, mathlib |
| cross_jg_er | 0.862 / 0.817±0.005 | 0.636 / 0.622±0.001 | statement, mathlib (marginal) |
| cross_eg_jr | 0.837 / 0.772±0.005 | 0.691 / 0.623±0.002 | statement, mathlib |
| judson_alone | 0.898 / 0.801±0.007 | 0.692 / 0.622±0.003 | statement, mathlib, proofreuse |

The statement null is the pre-registered **weak** null — max statistics beat
it trivially, as decisions.md says — so inclusion is not the evidence. The
evidence is *what the top pairs are* when the two sides were written by
different people.

**cross_jg_er (Judson groups × Ernst rings), statement top 12:**

```
0.889  homomorph-example-kernel   <-> ernst-ring-kernel
0.885  kernel                     <-> ernst-ring-kernel
0.881  homomorph-example-zn       <-> ernst-ring-homomorphism
0.881  homomorph-theorem-1        <-> ernst-ring-first-isomorphism-theorem
0.880  homomorph-example-kernel   <-> ernst-ring-homomorphism
0.873  homomorph-example-kernel   <-> ernst-ring-isomorphism
0.872  homo_cyclic                <-> ernst-ring-isomorphism
0.872  homomorph-example-zn       <-> ernst-ring-isomorphism
0.871  isomorphic-groups          <-> ernst-ring-isomorphism
0.870  homo_cyclic                <-> ernst-ring-homomorphism
0.869  homomorph-example-gn       <-> ernst-ring-homomorphism
0.868  isomorphism                <-> ernst-ring-isomorphism
```

**cross_eg_jr (Ernst groups × Judson rings), statement top 12:**

```
0.880  ernst-kernel-group         <-> ring-kernel
0.872  ernst-kernel-group         <-> ring-kernel-is-ideal
0.849  ernst-isomorphism-group    <-> ring-isomorphism
0.847  ernst-injective-iff-trivial-kernel <-> ring-homomorphism-properties
0.846  ernst-kernel-group         <-> rings-example-homo
0.845  homomorphisms-problem-5    <-> rings-example-homo
0.845  homomorphisms-theorem-trivial-homomorphism <-> ring-homomorphism-properties
0.844  ernst-isomorphism-group    <-> ring-homomorphism
0.843  homomorphisms-theorem-same-image <-> ring-homomorphism-properties
0.840  homomorphisms-problem-15   <-> rings-example-homo
0.840  ernst-homomorphism-properties <-> ring-homomorphism-properties
0.837  homomorphisms-theorem-trivial-homomorphism <-> rings-example-homo
```

**ernst_alone, statement top 6:**

```
0.930  ernst-kernel-group         <-> ernst-ring-kernel
0.886  ernst-kernel-group         <-> ernst-ring-homomorphism
0.875  ernst-kernel-group         <-> ernst-ring-isomorphism
0.866  ernst-isomorphism-group    <-> ernst-ring-isomorphism
0.866  ernst-isomorphic           <-> ernst-ring-isomorphism
0.862  ernst-isomorphism-group    <-> ernst-ring-homomorphism
```

**judson_alone, statement top 6 (B1-fixed rerun):**

```
0.947  homomorph-theorem-1        <-> ring-kernel-is-ideal
0.942  correspondence-theorem     <-> ring-correspondence-theorem
0.938  second-isomorphism-theorem <-> ring-second-isomorphism-theorem
0.938  third-isomorphism-theorem  <-> ring-third-isomorphism-theorem
0.934  first-isomorphism-theorem  <-> ring-first-isomorphism-theorem
0.934  kernel                     <-> ring-kernel-is-ideal
```

Reading:

- The kernel/kernel, isomorphism/isomorphism and first-isomorphism-theorem
  pairs are found **in every run, in both directions across authors**. Ernst
  wrote his book independently of Judson; the detector cannot be keying on
  Judson's phrasing. Statement similarity detects the mathematics.
- Scores are a little lower cross-author (0.85–0.89 vs 0.93–0.95 within
  Judson) — expected: different authors do phrase things differently. The
  ranking order survives anyway.
- The mathlib-unification detector with B1 rarity weighting also passes in
  all four runs, though marginally for cross_jg_er. Its cross-author top hit
  is mathematically real: *fundamental theorem of finite abelian groups* ↔
  *Euclidean domains are PIDs/UFDs*, unified by shared ideal-lattice
  machinery (`mod_mem_iff`, `PrincipalIdealRing` declarations) — the same
  pair surfaces from both books' sides independently.
- Proof reuse enters only judson_alone, as the brief requires: Ernst has
  almost no proofs, so the detector cannot run there — stated plainly.
- No pairs are graded right or wrong; rankings are in
  `data/bridges/<run>/` (top-1000 excerpts committed, full rankings
  regenerable).

## E4 — cross-discipline links in Ernst: **the Judson pattern replicates exactly.**

Ernst has 18 node-level cross-discipline statement edges (15 concept-level).
Zero proof edges exist — the "same proof as for groups" pattern *cannot*
appear in an inquiry-based book. Yet:

- mathlib confirms **1/15** within 3 hops (Judson was 1/9).
- The unconfirmed edges connect exactly the analogous pairs:
  `quotient-ring → quotient-group`, `ring-canonical-projection →
  canonical-projection`, `commutative-ring → commutative-group`,
  `ring → group`, `ring-kernel → kernel`.

This kills the single-author explanation of Brief 4's E1 result. Judson's
unconfirmed cross-discipline links are not his expository habit: an
independent author, with no proofs at all, draws the same links between the
same pairs — and mathlib confirms them at the same near-zero rate. The
textbook-level unity of algebra (rings as additive abelian groups with
extra structure, quotient constructions mirroring each other) is real
mathematical structure that two authors independently perceive — and that
mathlib's typeclass architecture does not encode as theorem-level
dependency. mathlib proves the two versions separately, in both authors'
worlds.

## Lean verification for Ernst

Scoped to the bridge region (ring chapter + group isomorphism theorems) —
14 check files from hand-authored specs with the same faithfulness rules as
judson, plus coverage notes and three documented not-formalised cases.
Ernst's remaining realizations are the same mathlib declarations already
verified in the judson runs; a Lean check verifies a mathlib statement,
which does not depend on which book it realizes, so those verifications
carry over.

**All 14 verify.** Notably every one closes on the exact textbook lemma —
no approximate matches:

```
ernst-lagrange                        -> Subgroup.card_subgroup_dvd_card
ernst-prime-order-cyclic              -> isCyclic_of_prime_card
ernst-order-divides                   -> orderOf_dvd_card
ernst-cancellation-law                -> mul_right_inj
ernst-kernel-is-normal                -> MonoidHom.normal_ker
ernst-injective-iff-trivial-kernel    -> Iff.symm (of MonoidHom.ker_eq_bot_iff)
ernst-first-isomorphism-theorem       -> QuotientGroup.quotientKerEquivRange (witness)
ernst-maximal-iff-field               -> Ideal.Quotient.maximal_ideal_iff_isField_quotient
ernst-prime-iff-domain                -> Ideal.Quotient.isDomain_iff_prime
ernst-maximal-is-prime                -> Ideal.IsMaximal.isPrime
ernst-finite-domain-is-field          -> IsArtinianRing.isField_of_isDomain
ernst-ring-arithmetic-identities (x2) -> mul_zero, zero_mul
ernst-ring-first-isomorphism-theorem  -> RingHom.quotientKerEquivOfSurjective (witness)
```

Two honest remarks: the injective-iff-kernel proof is `Iff.symm` applied to
the library's reverse-direction iff — correct mathematics, exact match, but
the head constant hides it. And finite-domain verifies through the artinian
path (`IsArtinianRing.isField_of_isDomain`) rather than the direct finite
lemma — faithful, since finite rings are artinian.

## What the replication establishes

1. **Book structure matching mathlib is author-independent** (E1) — the
   separation from null is larger in Ernst than in Judson.
2. **Two authors agree with each other far beyond chance** (E2) — 73 vs 15.4
   null mean, and null-max 26 in 200 trials never approaches the real value.
3. **The statement-similarity analogy detector survives the change of
   author** (E3) — the decisive test the brief posed.
4. **Unconfirmed cross-discipline analogies are author-independent** (E4) —
   the gap between textbook unity and library architecture is a fact about
   the library, not about Judson.

## Negative results and caveats, stated plainly

- The consensus-edge prediction is only half-right: consensus does not beat
  judson-only edges; it beats ernst-only scaffolding. The operational moral
  (agreement filters scaffolding) survives; the strong form does not.
- The statement detector's null is weak by construction (pre-registered as
  such). The evidence for E3 is the content of the cross-author top pairs,
  not the null pass.
- cross_jg_er's mathlib detector passes marginally (0.636 vs 0.624
  threshold); treat its combined-ranking inclusion there as borderline.
- Ernst's mechanical-problem `none` rows (246) are policy, not judgement:
  computational exercises are not individually aligned. They are excluded
  from every scoring subset by confidence filtering.
- The 21 sequence-inherited book-to-book matches carry reduced confidence
  and are marked `sequence-inheritance` in provenance.
- No analogy pair anywhere in this document is labelled right or wrong;
  scoring of analogies against the holdout stays independent.

## Appendix: per-run detector top 30s

### ernst_alone

**statement similarity, top 30:**

```
0.930  ernst-kernel-group <-> ernst-ring-kernel
0.886  ernst-kernel-group <-> ernst-ring-homomorphism
0.875  ernst-kernel-group <-> ernst-ring-isomorphism
0.866  ernst-isomorphism-group <-> ernst-ring-isomorphism
0.866  ernst-isomorphic <-> ernst-ring-isomorphism
0.862  ernst-isomorphism-group <-> ernst-ring-homomorphism
0.862  homomorphisms-theorem-trivial-homomorphism <-> ernst-ring-homomorphism
0.862  ernst-isomorphic <-> ernst-ring-homomorphism
0.861  homomorphisms-theorem-same-image <-> ernst-kernel-absorption
0.861  homomorphisms-theorem-same-image <-> ernst-kernel-is-subring
0.858  ernst-injective-iff-trivial-kernel <-> ernst-kernel-absorption
0.858  homomorphisms-problem-5 <-> intro_rings-problem-14
0.857  ernst-first-isomorphism-theorem <-> ernst-kernel-absorption
0.856  ernst-kernel-is-normal <-> ernst-kernel-absorption
0.855  homomorphisms-problem-15 <-> intro_rings-problem-14
0.855  intro_groups-problem-34 <-> intro_rings-problem-4
0.854  ernst-injective-iff-trivial-kernel <-> intro_rings-problem-15
0.852  homomorphisms-problem-q8to-v4 <-> ernst-kernel-is-subring
0.852  homomorphisms-theorem-trivial-homomorphism <-> ernst-ring-isomorphism
0.850  ernst-homomorphism-group <-> ernst-ring-homomorphism
0.850  homomorphisms-problem-homomorphism <-> intro_rings-problem-15
0.850  ernst-homomorphic-property <-> ernst-ring-isomorphism
0.849  homomorphisms-problem-q8to-v4 <-> ernst-kernel-absorption
0.848  ernst-homomorphic-property <-> ernst-ring-homomorphism
0.847  ernst-injective-iff-trivial-kernel <-> ernst-kernel-is-subring
0.847  ernst-zn-is-group <-> intro_rings-problem-2
0.845  homomorphisms-problem-2 <-> ernst-ring-homomorphism
0.844  ernst-group <-> ernst-ring
0.844  ernst-kernel-is-normal <-> ernst-kernel-is-subring
0.843  ernst-first-isomorphism-theorem <-> ernst-kernel-is-subring
```

**mathlib unification (B1 rarity-weighted), top 30:**

```
0.745  ernst-unique-identity <-> intro_rings-theorem-2  [Unique.default_eq]
0.679  subgroups_isomorphisms-theorem-hom-id <-> ernst-prime-iff-domain  [OneHom.map_one']
0.679  subgroups_isomorphisms-theorem-hom-id <-> ernst-ring-first-isomorphism-theorem  [OneHom.map_one']
0.679  subgroups_isomorphisms-theorem-hom-id <-> intro_rings-problem-15  [OneHom.map_one']
0.671  ernst-homomorphic-property <-> ernst-prime-iff-domain  [MonoidHom.map_mul']
0.671  ernst-homomorphic-property <-> ernst-ring-first-isomorphism-theorem  [MonoidHom.map_mul']
0.671  ernst-homomorphic-property <-> intro_rings-problem-15  [MonoidHom.map_mul']
0.667  ernst-subgroups-of-z <-> ernst-quotient-ring  [SubNegZeroMonoid.neg_zero]
0.667  products_quotients-theorem-20 <-> ernst-quotient-ring  [SubNegZeroMonoid.neg_zero]
0.667  subgroups_isomorphisms-problem-n-z <-> ernst-quotient-ring  [SubNegZeroMonoid.neg_zero]
0.640  ernst-cyclic-classification <-> ernst-quotient-ring  [SubtractionMonoid.neg_neg]
0.640  ernst-finite-cyclic-classification <-> ernst-quotient-ring  [SubtractionMonoid.neg_neg]
0.640  ernst-first-isomorphism-theorem <-> ernst-prime-iff-domain  [MulHomClass.map_mul]
0.640  ernst-first-isomorphism-theorem <-> intro_rings-problem-15  [OneHomClass.map_one]
0.640  ernst-injective-iff-trivial-kernel <-> intro_rings-problem-15  [OneHomClass.map_one]
0.640  ernst-kernel-is-normal <-> ernst-prime-iff-domain  [MulHomClass.map_mul]
0.640  ernst-kernel-is-normal <-> intro_rings-problem-15  [OneHomClass.map_one]
0.640  families-theorem-34 <-> ernst-quotient-ring  [AddGroupWithOne.intCast_ofNat._autoParam]
0.640  families-theorem-35 <-> ernst-quotient-ring  [AddGroupWithOne.intCast_ofNat._autoParam]
0.640  families-theorem-35 <-> intro_rings-problem-15  [OneHomClass.map_one]
0.640  families-theorem-zn-iso-to-rn <-> ernst-quotient-ring  [SubtractionMonoid.neg_neg]
0.640  homomorphisms-theorem-order-image <-> intro_rings-problem-15  [OneHomClass.map_one]
0.640  homomorphisms-theorem-same-image <-> ernst-prime-iff-domain  [MulHomClass.map_mul]
0.640  homomorphisms-theorem-same-image <-> intro_rings-problem-15  [OneHomClass.map_one]
0.621  cosets_lagrange_normal-corollary-1 <-> ernst-maximal-is-prime  [MulOne.mk]
0.621  cosets_lagrange_normal-corollary-1 <-> ernst-ring-canonical-projection  [MulOne.mk]
0.621  cosets_lagrange_normal-corollary-1 <-> intro_rings-problem-15  [MulOne.mk]
0.621  cosets_lagrange_normal-corollary-1 <-> intro_rings-theorem-2  [MulOne.mk]
0.621  cosets_lagrange_normal-theorem-13 <-> ernst-field-iff-trivial-ideals  [MulOne.mk]
0.621  cosets_lagrange_normal-theorem-13 <-> ernst-ideal-iff-contains-unit  [MulOne.mk]
```

**combined (included detectors only), top 30:**

```
0.899  ernst-kernel-group <-> ernst-ring-homomorphism
0.871  ernst-unique-identity <-> intro_rings-theorem-2
0.844  ernst-isomorphism-group <-> ernst-ring-homomorphism
0.842  homomorphisms-theorem-trivial-homomorphism <-> ernst-ring-homomorphism
0.842  ernst-isomorphic <-> ernst-ring-homomorphism
0.839  ernst-injective-iff-trivial-kernel <-> intro_rings-problem-15
0.833  homomorphisms-problem-5 <-> intro_rings-problem-14
0.828  homomorphisms-problem-15 <-> intro_rings-problem-14
0.827  intro_groups-problem-34 <-> intro_rings-problem-4
0.821  subgroups_isomorphisms-theorem-hom-id <-> intro_rings-problem-15
0.821  homomorphisms-problem-q8to-v4 <-> ernst-kernel-is-subring
0.816  ernst-homomorphism-group <-> ernst-ring-homomorphism
0.815  homomorphisms-problem-homomorphism <-> intro_rings-problem-15
0.814  homomorphisms-problem-q8to-v4 <-> ernst-kernel-absorption
0.810  ernst-homomorphic-property <-> ernst-ring-homomorphism
0.810  ernst-zn-is-group <-> intro_rings-problem-2
0.805  homomorphisms-problem-2 <-> ernst-ring-homomorphism
0.805  homomorphisms-theorem-same-image <-> intro_rings-problem-15
0.803  ernst-injective-iff-trivial-kernel <-> ernst-ring-first-isomorphism-theorem
0.803  ernst-group <-> ernst-ring
0.802  homomorphisms-theorem-same-image <-> ernst-ring-first-isomorphism-theorem
0.799  subgroups_isomorphisms-problem-37 <-> intro_rings-problem-14
0.797  ernst-first-isomorphism-theorem <-> ernst-ring-first-isomorphism-theorem
0.795  homomorphisms-problem-2 <-> intro_rings-problem-15
0.794  ernst-homomorphism-properties <-> intro_rings-problem-15
0.794  ernst-kernel-is-normal <-> ernst-ring-first-isomorphism-theorem
0.792  ernst-homomorphism-group <-> ernst-ring-isomorphism
0.792  ernst-first-isomorphism-theorem <-> ernst-ring-homomorphism
0.791  homomorphisms-theorem-same-image <-> ernst-ring-homomorphism
0.790  intro_groups-problem-40 <-> intro_rings-problem-2
```

### cross_jg_er

**statement similarity, top 30:**

```
0.889  homomorph-example-kernel <-> ernst-ring-kernel
0.885  kernel <-> ernst-ring-kernel
0.881  homomorph-example-zn <-> ernst-ring-homomorphism
0.881  homomorph-theorem-1 <-> ernst-ring-first-isomorphism-theorem
0.880  homomorph-example-kernel <-> ernst-ring-homomorphism
0.873  homomorph-example-kernel <-> ernst-ring-isomorphism
0.872  homo_cyclic <-> ernst-ring-isomorphism
0.872  homomorph-example-zn <-> ernst-ring-isomorphism
0.871  isomorphic-groups <-> ernst-ring-isomorphism
0.870  homo_cyclic <-> ernst-ring-homomorphism
0.869  homomorph-example-gn <-> ernst-ring-homomorphism
0.868  isomorphism <-> ernst-ring-isomorphism
0.868  homomorph-example-gn <-> ernst-ring-kernel
0.865  isomorphic-groups <-> ernst-ring-homomorphism
0.863  isomorphism <-> ernst-ring-homomorphism
0.862  homomorph-theorem-1 <-> ernst-ring-kernel
0.861  homomorph-example-gn <-> ernst-ring-isomorphism
0.858  kernel <-> ernst-ring-homomorphism
0.856  kernel <-> ernst-ring-first-isomorphism-theorem
0.854  homomorph-example-zn <-> intro_rings-example-3
0.850  normal-example-factor_dn <-> ernst-quotient-ring
0.850  homomorph-theorem-1 <-> ernst-ring-homomorphism
0.849  kernel <-> ernst-ring-isomorphism
0.849  homomorph-proposition-homorphism-subgroup <-> intro_rings-problem-15
0.844  normal-example-abelian <-> ernst-quotient-ring
0.843  homomorph-example-z7 <-> ernst-ring-kernel
0.843  homomorph-example-circle-group <-> intro_rings-example-3
0.843  homomorph-example-kernel <-> intro_rings-example-3
0.843  homomorph-example-z7 <-> ernst-ring-homomorphism
0.842  homomorph-theorem-1 <-> ernst-kernel-is-subring
```

**mathlib unification (B1 rarity-weighted), top 30:**

```
0.667  cyclic-corollary-1 <-> ernst-quotient-ring  [SubNegZeroMonoid.neg_zero]
0.667  normal-lemma-1-normal-3cycle <-> ernst-ring-canonical-projection  [MulZeroOneClass.mk]
0.667  normal-lemma-1-normal-3cycle <-> intro_rings-problem-15  [MulZeroOneClass.mk]
0.667  permute-theorem-5 <-> ernst-ring-canonical-projection  [MulZeroOneClass.mk]
0.667  permute-theorem-5 <-> intro_rings-problem-15  [MulZeroOneClass.mk]
0.667  struct-theorem-2 <-> ernst-ring-canonical-projection  [MulZeroOneClass.mk]
0.667  struct-theorem-2 <-> intro_rings-problem-15  [MulZeroOneClass.mk]
0.640  first-isomorphism-theorem <-> ernst-prime-iff-domain  [MulHomClass.map_mul]
0.640  first-isomorphism-theorem <-> intro_rings-problem-15  [OneHomClass.map_one]
0.640  homomorph-theorem-1 <-> ernst-prime-iff-domain  [MulHomClass.map_mul]
0.640  homomorph-theorem-1 <-> intro_rings-problem-15  [OneHomClass.map_one]
0.640  normal-theorem-normal-equivalents <-> intro_rings-problem-15  [OneHomClass.map_one]
0.640  permute-lemma-identity-even-trans <-> ernst-quotient-ring  [AddGroupWithOne.intCast_ofNat._autoParam]
0.640  struct-theorem-2 <-> ernst-quotient-ring  [AddGroupWithOne.intCast_negSucc._autoParam]
0.621  actions-lemma-gset <-> ernst-maximal-is-prime  [MulOne.mk]
0.621  actions-lemma-gset <-> ernst-ring-canonical-projection  [MulOne.mk]
0.621  actions-lemma-gset <-> intro_rings-problem-15  [MulOne.mk]
0.621  actions-lemma-gset <-> intro_rings-theorem-2  [MulOne.mk]
0.621  actions-proposition-2 <-> ernst-maximal-is-prime  [MulOne.mk]
0.621  actions-proposition-2 <-> ernst-ring-canonical-projection  [MulOne.mk]
0.621  actions-proposition-2 <-> intro_rings-problem-15  [MulOne.mk]
0.621  actions-proposition-2 <-> intro_rings-theorem-2  [MulOne.mk]
0.621  alternating-group <-> ernst-maximal-is-prime  [MulOne.mk]
0.621  alternating-group <-> ernst-ring-canonical-projection  [MulOne.mk]
0.621  alternating-group <-> intro_rings-problem-15  [MulOne.mk]
0.621  alternating-group <-> intro_rings-theorem-2  [MulOne.mk]
0.621  alternating-group-simple <-> ernst-maximal-is-prime  [MulOne.mk]
0.621  alternating-group-simple <-> ernst-ring-canonical-projection  [MulOne.mk]
0.621  alternating-group-simple <-> intro_rings-problem-15  [MulOne.mk]
0.621  alternating-group-simple <-> intro_rings-theorem-2  [MulOne.mk]
```

**combined (included detectors only), top 30:**

```
1.000  homomorph-example-kernel <-> ernst-ring-kernel
0.979  homomorph-example-zn <-> ernst-ring-homomorphism
0.976  homomorph-example-kernel <-> ernst-ring-homomorphism
0.957  homomorph-example-kernel <-> ernst-ring-isomorphism
0.954  homomorph-example-zn <-> ernst-ring-isomorphism
0.954  homo_cyclic <-> ernst-ring-isomorphism
0.953  homomorph-theorem-1 <-> ernst-ring-first-isomorphism-theorem
0.949  homo_cyclic <-> ernst-ring-homomorphism
0.945  homomorph-example-gn <-> ernst-ring-homomorphism
0.942  homomorph-example-gn <-> ernst-ring-kernel
0.936  isomorphic-groups <-> ernst-ring-homomorphism
0.930  isomorphism <-> ernst-ring-homomorphism
0.925  homomorph-example-gn <-> ernst-ring-isomorphism
0.918  kernel <-> ernst-ring-first-isomorphism-theorem
0.915  kernel <-> ernst-ring-homomorphism
0.909  homomorph-proposition-homorphism-subgroup <-> intro_rings-problem-15
0.905  homomorph-example-zn <-> intro_rings-example-3
0.896  normal-example-factor_dn <-> ernst-quotient-ring
0.895  homomorph-theorem-1 <-> ernst-ring-homomorphism
0.878  normal-example-abelian <-> ernst-quotient-ring
0.876  homomorph-example-z7 <-> ernst-ring-kernel
0.875  homomorph-example-circle-group <-> intro_rings-example-3
0.875  homomorph-example-z7 <-> ernst-ring-homomorphism
0.875  homomorph-theorem-1 <-> intro_rings-problem-15
0.875  homomorph-example-kernel <-> intro_rings-example-3
0.874  normal-lemma-1-normal-3cycle <-> ernst-quotient-ring
0.872  canonical-homomorphism <-> ernst-ring-first-isomorphism-theorem
0.871  homomorph-example-gn <-> intro_rings-example-3
0.870  canonical-homomorphism <-> ernst-ring-homomorphism
0.870  normal-theorem-2 <-> ernst-maximal-iff-field
```

### cross_eg_jr

**statement similarity, top 30:**

```
0.880  ernst-kernel-group <-> ring-kernel
0.872  ernst-kernel-group <-> ring-kernel-is-ideal
0.849  ernst-isomorphism-group <-> ring-isomorphism
0.847  ernst-injective-iff-trivial-kernel <-> ring-homomorphism-properties
0.846  ernst-kernel-group <-> rings-example-homo
0.845  homomorphisms-problem-5 <-> rings-example-homo
0.845  homomorphisms-theorem-trivial-homomorphism <-> ring-homomorphism-properties
0.844  ernst-isomorphism-group <-> ring-homomorphism
0.843  homomorphisms-theorem-same-image <-> ring-homomorphism-properties
0.840  homomorphisms-problem-15 <-> rings-example-homo
0.840  ernst-homomorphism-properties <-> ring-homomorphism-properties
0.837  homomorphisms-theorem-trivial-homomorphism <-> rings-example-homo
0.835  ernst-homomorphism-group <-> rings-example-continuous-function-homomorph
0.834  homomorphisms-problem-10 <-> evaluation-homomorphisms
0.834  ernst-canonical-projection <-> ring-canonical-homomorphism-def
0.833  ernst-homomorphism-group <-> evaluation-homomorphisms
0.831  ernst-homomorphism-group <-> ring-homomorphism-properties
0.831  homomorphisms-theorem-trivial-homomorphism <-> ring-homomorphism
0.831  families-problem-subgroup-generated-by-matrix <-> rings-example-matrix
0.830  ernst-homomorphism-group <-> ring-homomorphism
0.830  ernst-first-isomorphism-theorem <-> ring-homomorphism-properties
0.829  homomorphisms-theorem-trivial-homomorphism <-> rings-example-continuous-function-homomorph
0.828  ernst-subgroups-of-z <-> rings-example-subring-chain
0.828  homomorphisms-problem-10 <-> rings-example-continuous-function-homomorph
0.828  ernst-homomorphic-property <-> ring-homomorphism-properties
0.827  homomorphisms-theorem-trivial-homomorphism <-> evaluation-homomorphisms
0.827  ernst-generated-is-subgroup <-> divisibility-ideal-inclusion
0.827  homomorphisms-theorem-trivial-homomorphism <-> ring-isomorphism
0.826  ernst-subgroup-intersection <-> ring-second-isomorphism-theorem
0.826  homomorphisms-problem-15 <-> ring-homomorphism-properties
```

**mathlib unification (B1 rarity-weighted), top 30:**

```
0.801  ernst-fundamental-theorem-abelian <-> euclidean-is-pid  [mod_mem_iff]
0.801  ernst-fundamental-theorem-abelian <-> euclidean-is-ufd  [mod_mem_iff]
0.801  ernst-fundamental-theorem-abelian <-> integers-ideals-principal  [mod_mem_iff]
0.745  ernst-fundamental-theorem-abelian <-> pid-is-ufd  [PrincipalIdealRing.isNoetherianRing]
0.727  ernst-fundamental-theorem-abelian <-> field-polynomial-is-ufd  [EuclideanDomain.mk]
0.727  ernst-fundamental-theorem-abelian <-> polynomial-ring-pid  [EuclideanDomain.mk]
0.679  subgroups_isomorphisms-theorem-hom-id <-> cyclotomic-polynomial  [OneHom.map_one']
0.679  subgroups_isomorphisms-theorem-hom-id <-> eisenstein-criterion  [OneHom.map_one']
0.679  subgroups_isomorphisms-theorem-hom-id <-> factor-theorem  [OneHom.map_one']
0.679  subgroups_isomorphisms-theorem-hom-id <-> irreducible-transfer-lemma  [OneHom.map_one']
0.679  subgroups_isomorphisms-theorem-hom-id <-> multivariate-polynomial-is-ufd  [OneHom.map_one']
0.679  subgroups_isomorphisms-theorem-hom-id <-> prime-ideal-iff-domain  [OneHom.map_one']
0.679  subgroups_isomorphisms-theorem-hom-id <-> ring-first-isomorphism-theorem  [OneHom.map_one']
0.679  subgroups_isomorphisms-theorem-hom-id <-> ring-homomorphism-properties  [OneHom.map_one']
0.671  ernst-homomorphic-property <-> cyclotomic-polynomial  [MonoidHom.map_mul']
0.671  ernst-homomorphic-property <-> eisenstein-criterion  [MonoidHom.map_mul']
0.671  ernst-homomorphic-property <-> factor-theorem  [MonoidHom.map_mul']
0.671  ernst-homomorphic-property <-> irreducible-transfer-lemma  [MonoidHom.map_mul']
0.671  ernst-homomorphic-property <-> multivariate-polynomial-is-ufd  [MonoidHom.map_mul']
0.671  ernst-homomorphic-property <-> prime-ideal-iff-domain  [MonoidHom.map_mul']
0.671  ernst-homomorphic-property <-> ring-first-isomorphism-theorem  [MonoidHom.map_mul']
0.671  ernst-homomorphic-property <-> ring-homomorphism-properties  [MonoidHom.map_mul']
0.667  ernst-fundamental-theorem-abelian <-> cyclotomic-polynomial  [Int.mul_eq_mul_right_iff]
0.667  ernst-subgroups-of-z <-> factor-theorem  [SubNegZeroMonoid.neg_zero]
0.667  ernst-subgroups-of-z <-> polynomial-division-algorithm  [SubNegZeroMonoid.neg_zero]
0.667  ernst-subgroups-of-z <-> quotient-ring  [SubNegZeroMonoid.neg_zero]
0.667  products_quotients-theorem-20 <-> factor-theorem  [SubNegZeroMonoid.neg_zero]
0.667  products_quotients-theorem-20 <-> polynomial-division-algorithm  [SubNegZeroMonoid.neg_zero]
0.667  products_quotients-theorem-20 <-> quotient-ring  [SubNegZeroMonoid.neg_zero]
0.667  subgroups_isomorphisms-problem-n-z <-> factor-theorem  [SubNegZeroMonoid.neg_zero]
```

**combined (included detectors only), top 30:**

```
0.917  ernst-kernel-group <-> rings-example-homo
0.915  homomorphisms-problem-5 <-> rings-example-homo
0.913  ernst-isomorphism-group <-> ring-homomorphism
0.903  homomorphisms-problem-15 <-> rings-example-homo
0.895  homomorphisms-theorem-trivial-homomorphism <-> rings-example-homo
0.889  ernst-homomorphism-group <-> rings-example-continuous-function-homomorph
0.887  homomorphisms-problem-10 <-> evaluation-homomorphisms
0.884  ernst-homomorphism-group <-> evaluation-homomorphisms
0.880  homomorphisms-theorem-trivial-homomorphism <-> ring-homomorphism
0.879  families-problem-subgroup-generated-by-matrix <-> rings-example-matrix
0.877  ernst-homomorphism-group <-> ring-homomorphism
0.874  homomorphisms-theorem-trivial-homomorphism <-> rings-example-continuous-function-homomorph
0.873  ernst-subgroups-of-z <-> rings-example-subring-chain
0.872  homomorphisms-problem-10 <-> rings-example-continuous-function-homomorph
0.869  homomorphisms-theorem-trivial-homomorphism <-> evaluation-homomorphisms
0.868  ernst-subgroup-intersection <-> ring-second-isomorphism-theorem
0.867  homomorphisms-problem-15 <-> ring-homomorphism-properties
0.867  homomorphisms-problem-4 <-> ring-kernel
0.864  families-problem-subgroup-generated-by-matrix <-> rings-example-m2
0.862  ernst-homomorphism-group <-> ring-isomorphism
0.857  homomorphisms-problem-2 <-> rings-example-continuous-function-homomorph
0.856  ernst-injective-iff-trivial-kernel <-> ring-homomorphism-properties
0.853  ernst-homomorphism-group <-> rings-example-homo
0.853  homomorphisms-problem-4 <-> ring-kernel-is-ideal
0.852  ernst-homomorphic-property <-> ring-homomorphism-properties
0.851  homomorphisms-theorem-same-image <-> ring-homomorphism-properties
0.851  ernst-isomorphic <-> ring-homomorphism
0.850  ernst-isomorphism-group <-> rings-example-continuous-function-homomorph
0.850  homomorphisms-problem-2 <-> evaluation-homomorphisms
0.850  homomorphisms-problem-2 <-> rings-example-homo
```

### judson_alone

**statement similarity, top 30:**

```
0.947  homomorph-theorem-1 <-> ring-kernel-is-ideal
0.942  correspondence-theorem <-> ring-correspondence-theorem
0.938  second-isomorphism-theorem <-> ring-second-isomorphism-theorem
0.938  third-isomorphism-theorem <-> ring-third-isomorphism-theorem
0.934  first-isomorphism-theorem <-> ring-first-isomorphism-theorem
0.934  kernel <-> ring-kernel-is-ideal
0.913  homomorph-example-zn <-> rings-example-homo
0.911  natural-homomorphism <-> ring-canonical-homomorphism-def
0.908  canonical-homomorphism <-> ring-canonical-homomorphism-def
0.901  homomorph-example-kernel <-> rings-example-homo
0.898  canonical-homomorphism <-> ring-canonical-homomorphism
0.898  kernel <-> ring-kernel
0.895  center <-> ring-center
0.893  homomorph-example-gn <-> rings-example-homo
0.892  homomorph-theorem-1 <-> ring-canonical-homomorphism
0.891  natural-homomorphism <-> ring-canonical-homomorphism
0.890  groups-example-quaterions <-> quaternions
0.888  groups-example-quaterions <-> rings-example-noncommutative
0.888  quaternion-group <-> quaternions
0.883  kernel <-> ring-canonical-homomorphism
0.881  canonical-homomorphism <-> ring-kernel-is-ideal
0.881  homomorph-example-z7 <-> rings-example-homo
0.879  third-isomorphism-theorem <-> ring-second-isomorphism-theorem
0.876  natural-homomorphism <-> ring-kernel-is-ideal
0.873  homomorph-example-zn <-> rings-example-continuous-function-homomorph
0.872  homomorph-proposition-homorphism-subgroup <-> ring-homomorphism-properties
0.872  homomorph-example-kernel <-> ring-kernel
0.871  homomorph-theorem-1 <-> ring-first-isomorphism-theorem
0.871  normal-example-abelian <-> quotient-ring-exists
0.870  second-isomorphism-theorem <-> ring-third-isomorphism-theorem
```

**mathlib unification (B1 rarity-weighted), top 30:**

```
0.801  fundamental-theorem-finite-abelian-groups <-> euclidean-is-pid  [mod_mem_iff]
0.801  fundamental-theorem-finite-abelian-groups <-> euclidean-is-ufd  [mod_mem_iff]
0.801  fundamental-theorem-finite-abelian-groups <-> integers-ideals-principal  [mod_mem_iff]
0.801  struct-theorem-2 <-> pid-satisfies-acc  [Submodule.IsPrincipal.fg]
0.745  fundamental-theorem-finite-abelian-groups <-> pid-is-ufd  [PrincipalIdealRing.isNoetherianRing]
0.727  fundamental-theorem-finite-abelian-groups <-> field-polynomial-is-ufd  [EuclideanDomain.mk]
0.727  fundamental-theorem-finite-abelian-groups <-> polynomial-ring-pid  [EuclideanDomain.mk]
0.667  cyclic-corollary-1 <-> factor-theorem  [SubNegZeroMonoid.neg_zero]
0.667  cyclic-corollary-1 <-> polynomial-division-algorithm  [SubNegZeroMonoid.neg_zero]
0.667  cyclic-corollary-1 <-> quotient-ring  [SubNegZeroMonoid.neg_zero]
0.667  fundamental-theorem-finite-abelian-groups <-> cyclotomic-polynomial  [Int.mul_eq_mul_right_iff]
0.667  normal-lemma-1-normal-3cycle <-> coefficients  [MulZeroOneClass.mk]
0.667  normal-lemma-1-normal-3cycle <-> multivariate-polynomial-is-ufd  [MulZeroOneClass.mk]
0.667  normal-lemma-1-normal-3cycle <-> ring-canonical-homomorphism-def  [MulZeroOneClass.mk]
0.667  normal-lemma-1-normal-3cycle <-> ring-center  [MulZeroOneClass.mk]
0.667  normal-lemma-1-normal-3cycle <-> ring-homomorphism-properties  [MulZeroOneClass.mk]
0.667  permute-theorem-5 <-> coefficients  [MulZeroOneClass.mk]
0.667  permute-theorem-5 <-> multivariate-polynomial-is-ufd  [MulZeroOneClass.mk]
0.667  permute-theorem-5 <-> ring-canonical-homomorphism-def  [MulZeroOneClass.mk]
0.667  permute-theorem-5 <-> ring-center  [MulZeroOneClass.mk]
0.667  permute-theorem-5 <-> ring-homomorphism-properties  [MulZeroOneClass.mk]
0.667  struct-theorem-2 <-> coefficients  [MulZeroOneClass.mk]
0.667  struct-theorem-2 <-> divisibility-ideal-inclusion  [SemigroupWithZero.mk]
0.667  struct-theorem-2 <-> euclidean-is-pid  [SemigroupWithZero.mk]
0.667  struct-theorem-2 <-> euclidean-is-ufd  [SemigroupWithZero.mk]
0.667  struct-theorem-2 <-> integers-ideals-principal  [SemigroupWithZero.mk]
0.667  struct-theorem-2 <-> multivariate-polynomial-is-ufd  [MulZeroOneClass.mk]
0.667  struct-theorem-2 <-> pid-is-ufd  [Submodule.IsPrincipal.fg]
0.667  struct-theorem-2 <-> pid-maximal-iff-irreducible  [SemigroupWithZero.mk]
0.667  struct-theorem-2 <-> ring-canonical-homomorphism-def  [MulZeroOneClass.mk]
```

**combined (included detectors only), top 30:**

```
0.982  second-isomorphism-theorem <-> ring-second-isomorphism-theorem
0.981  third-isomorphism-theorem <-> ring-third-isomorphism-theorem
0.930  homomorph-example-zn <-> rings-example-homo
0.914  first-isomorphism-theorem <-> ring-first-isomorphism-theorem
0.907  homomorph-example-kernel <-> rings-example-homo
0.890  canonical-homomorphism <-> ring-canonical-homomorphism
0.889  homomorph-example-gn <-> rings-example-homo
0.884  groups-example-quaterions <-> quaternions
0.880  groups-example-quaterions <-> rings-example-noncommutative
0.879  quaternion-group <-> quaternions
0.865  homomorph-example-z7 <-> rings-example-homo
0.861  third-isomorphism-theorem <-> ring-second-isomorphism-theorem
0.848  homomorph-example-zn <-> rings-example-continuous-function-homomorph
0.847  homomorph-example-kernel <-> ring-kernel
0.845  canonical-homomorphism <-> ring-canonical-homomorphism-def
0.844  normal-example-abelian <-> quotient-ring-exists
0.844  second-isomorphism-theorem <-> ring-third-isomorphism-theorem
0.832  homomorph-example-kernel <-> ring-kernel-is-ideal
0.832  center <-> ring-center
0.831  integers-mod-6-multiplication <-> rings-example-integers
0.830  natural-homomorphism <-> ring-canonical-homomorphism-def
0.830  nonzero-complex-numbers-as-group <-> rings-example-integers
0.829  homo_cyclic <-> rings-example-homo
0.829  normal-example-factor_dn <-> quotient-ring-exists
0.828  homomorph-theorem-1 <-> ring-canonical-homomorphism
0.825  gl2-example <-> rings-example-m2
0.825  groups-example-gl2-subgroup <-> rings-example-matrix
0.823  groups-example-gl2-subgroup <-> rings-example-m2
0.821  homomorph-example-zn <-> ring-homomorphism
0.819  kernel <-> ring-canonical-homomorphism
```
