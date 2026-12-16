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
