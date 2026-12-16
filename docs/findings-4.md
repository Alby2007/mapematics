# Findings 4: ring theory and the first bridges

Brief 4 — second discipline (ring theory) through the now discipline-agnostic
pipeline, plus the first cross-discipline analysis: dependencies (E1) and
analogies (E2). Group theory is frozen at tag `group-theory-v3.1`; nothing in
its outputs was modified.

## 1. Scope sizes (mathlib)

| scope | nodes | edges | theorems | instances | boundary |
|---|---|---|---|---|---|
| group theory (frozen) | 28,676 | 713,763 | 29,085 | 2,391 | 7,741 |
| union group+ring (rings3) | 39,648 | 1,087,374 | 39,420 | 3,013 | 11,951 |

Discipline tags in the union graph: 21,549 group-theory nodes, 5,945 ring-theory
nodes, 12,154 boundary. The ring addition is ~38% of the group scope — far under
the brief's 3x blowup threshold, so no cuts were needed.

**Scope decision documented here as required**: the initial scope (the brief's
module list) did not contain `Polynomial.content`, `IsPrimitive`, Gauss's lemma
or Eisenstein's criterion — they live in `Mathlib/RingTheory/Polynomial/`, which
the brief did not list. Since these are centrepiece content of Judson's domains
chapter, the scope was extended by that directory (+44 files, ~922
declaration-keywords, ~15% growth) plus `Mathlib/Algebra/Polynomial/FieldDivision.lean`
(one file holding the `EuclideanDomain K[X]` instance — what the brief meant by
polynomial "division"). This was the one unilateral scope judgment call; it is
the reason Gauss/Eisenstein/content appear in the results below at all.

Judson side: three chapters (`rings`, `poly`, `domains`) at the pinned commit,
187 new nodes (560 total with group chapters), 56 theorem-like blocks extracted
in layer 2 (hand-authored answers, no API key available).

## 2. Ring theory results next to group theory

The headline measurement, same scoring as Brief 3 (hop-1 = fraction of Judson
concept edges confirmed within 1 hop in mathlib's dependency graph; metric 2 =
fraction of mathlib concept edges recovered in Judson):

| subset | hop-1 real | hop-1 null | metric 2 real | metric 2 null | n |
|---|---|---|---|---|---|
| group v3.1, all | 50.0% | 9.6% | 23.2% | 3.7% | 145 |
| group v3.1, conf ≥ 0.85 | 59.7% | 7.7% | 29.1% | 4.3% | 91 |
| group v3.1, verified_full | 14.3% | 0.0% | 10.0% | 0.0% | 23 |
| **ring, all** | **44.2%** | **9.2%** | **10.9%** | **3.0%** | 100 |
| **ring, conf ≥ 0.85** | **51.4%** | **9.3%** | **18.8%** | **4.7%** | 76 |
| ring, verified_full | 10.0% | 0.0% | (n=19, noise) | | 19 |

Ring theory replicates the group-theory result: real confirmations beat the
degree-preserving null by ~5x at high confidence, and the high-confidence subset
confirms more often than the general population. The slightly lower rates than
group theory are at least partly structural — see the surprises section.

The verified_full row shows the same population artifact as in Brief 3 (only
results are formalisable; results rarely depend on each other directly, so the
subgraph is too sparse to measure). Nothing new there; the caveat carries over.

Breakdowns worth reporting:

- by chapter: rings 50.0% (54 edges), poly 38.5% (39), domains 42.9% (70) — no
  chapter is dead weight.
- by relation: statement_uses 58.6% vs proof_uses 27.6% — the same gap as group
  theory. mathlib's proofs take different routes far more often than its
  statements use different vocabulary; proof-level dependency is genuinely harder
  to confirm, in both disciplines, independently.
- by provenance: llm-extracted edges confirm at 46.7%, xref edges at 9.1% —
  layer-2 extraction is where the confirmation content lives.

Ring lean verification: 31 check files generated (15 exact?/apply? specs + 16
witnesses of three kinds). **All 31 verify** — 19 verified_full + 11
verified_partial at assembly after coverage decomposition (one concept,
`ring-arithmetic-identities` style trivial instances, is covered by not_formalised
entries). Headline verifications: Eisenstein's criterion
(`Polynomial.irreducible_of_eisenstein_criterion`, exact?), Gauss's primitive
product lemma (`Polynomial.IsPrimitive.mul`), maximal-iff-field and
prime-iff-domain (exact?), the CRT and first isomorphism theorem as exact-term
witnesses, and the instance chain EuclideanDomain→PID→UFD→ACC verified by
`noncomputable def … := inferInstance` typeclass resolution — the strongest
available check, since it exercises the actual instance graph in the pinned
environment.

## 3. Cross-discipline dependencies (E1)

Judson side: **11 cross-discipline edges**, of which **10 go ring → group**
(correct direction) and exactly one is a forward reference:
`judson-cyclic-theorem-6 → poly-corollary-zeros` — the nth-roots-of-unity proof
in the cyclic-groups chapter explicitly cites the polynomial-zeros corollary
proved later in the book. Genuine feature of the text, enforced as the single
whitelisted exception in the test suite.

Confirmation (concept-level realization reachability within 3 hops in the union
graph — the same semantics as scoring): **1 of 9 lifted cross edges confirms**,
against a null of 0.5%. The one confirmation is genuinely instructive:
`characteristic-order-lemma → order-of-element` at hop 1, via
`CharP.addOrderOf_one → addOrderOf`. It only appears when realizations are taken
from the concept layer rather than the frozen alignment rows — the concept layer
folds `addOrderOf` (the additive sibling) into `order-of-element`, while the
frozen group row lists only `orderOf`, and mathlib's additive/multiplicative
versions are `to_additive` siblings with no dependency path between them.
Read carefully: this does NOT mean mathlib's ring theory fails to build on its
group theory — the mathlib side shows the opposite (below). It means mathlib
does not prove the specific ring results *through the specific group theorems
Judson cites*. The dependency exists, but it is routed through the typeclass
plumbing, not through the textbook's theorem-level path — the same
different-proof-route effect as within disciplines, amplified.

mathlib side: **29,995 cross edges** from ring-theory declarations to
group-theory declarations in the union graph. The most-depended-on group
declarations are the additive-structure typeclass projections
(`AddMonoid.toAddZeroClass` 1,859 ring dependents, `Monoid.toNPow` 880, …) —
boring individually, but as a population they are the literal formal statement
of "a ring's addition forms an abelian group": ring theory in mathlib is built
on additive-group machinery everywhere, exactly as the textbook says it should
be. This asymmetry — pervasive structural reuse, rare theorem-level reuse — is
itself the most interesting finding of E1.

## 4. Analogies (E2)

Three independent detectors, reported separately, plus a combined ranking
(equal-weight mean of min-max-normalised scores; the combining rule is a
documented choice, not a tuned one).

### E2.1 statement similarity (masked embeddings)

Mask list fixed and documented in `extract/bridges/masking.py` (structure words
→ `object`/`subobject`/`specialsub`/`quotientobj`, etc.). Top pairs are the
textbook analogies, at high similarity:

- homomorph-theorem-1 ↔ ring-kernel-is-ideal (0.947)
- first/second/third isomorphism theorems ↔ their ring counterparts (0.90–0.94)
- correspondence-theorem ↔ ring-correspondence-theorem (0.932)
- canonical/natural homomorphism pairings (0.91)

This detector works because Judson himself reuses phrasing across the two
chapters — it measures the author's parallel exposition as much as the
mathematics. Honest caveat, stated in the rankings' favour and against it.

### E2.2 graph-structural similarity — a null result, reported plainly

Method: neighbourhood signatures (11 features per node — degrees, 2-hop reach,
clustering, depths, result-kind fractions), z-normalised, cosine similarity.
Null model: 25 degree-preserving randomisations of both graphs, fixed seed.

**real top-1 score 0.9966; null top-1 mean 0.9966.** The real graphs produce
exactly the scores random graphs with the same degree sequences produce. The
top pairs are semantically meaningless hub collisions (cyclic-generator ↔ ring).
Conclusion: at this scale (340 + 170 nodes, one textbook, hub-dominated),
positions in the two dependency graphs carry no analogy signal beyond degree.
The brief predicted this might happen; it did. The detector is included in the
combined ranking untuned — excluding it post hoc would be exactly the tuning
the brief forbids — and its effect is visible there as noise.

### E2.3 mathlib's own unification

Pairs whose realizations share a dependency-graph ancestor, weighted by global
inverse document frequency (after the first attempt — rarity within the small
closure sample — rewarded plumbing like `le_trans`; the IDF fix was a
methodological correction, not tuning against a gold list). Genuine
unifications surface, e.g.:

- struct-theorem-2 ↔ pid-satisfies-acc, sharing `Submodule.IsPrincipal.fg` —
  the finite-generation-of-submodules machinery underneath both the
  fundamental theorem of finite abelian groups and the PID ascending chain
  condition. This is a real mathematical unification mathlib itself makes.
- fundamental-theorem-finite-abelian-groups ↔ pid-is-ufd / euclidean-is-ufd,
  sharing `irreducible_iff_prime` — both are unique-factorization phenomena.
- a noise floor of trivial sharers (`Semigroup.mul_assoc` everywhere).

### top 30 combined pairs

Full data in `data/bridges/analogies_combined.jsonl` (top-1000 excerpt
committed). The top of the ranking is dominated by the statement detector plus
structural noise (the structural score saturates at ~0.99 for many pairs — see
the null result). Entries 1–30 include the isomorphism-theorem correspondences
(1, 9, 10, 30), the quaternion group ↔ quaternion ring pairing (5–7, 19), the
GL2/matrix-ring example pairings (12–14, 22, 29), the canonical homomorphism
pairing (27, which is also the only top-30 pair all three detectors scored),
and example-level pairings (Zn arithmetic, integers) that are correct but
shallow. Detector columns in the jsonl make clear which signal drove each pair.

## 5. Surprises

1. **The union-alignment contamination.** The first union-aware scoring pass
   collapsed metric 2 to 4.4% and halved the null — mechanically, because
   intra-group mathlib edges entered a population ring-theory Judson edges can
   never recover. The correct architecture (ring-only scoring + dedicated E1
   analysis) only became obvious after seeing the contamination. A real
   methodology lesson for the third discipline: subset construction must be
   discipline-pure even when the underlying graph is shared.
2. **Cross-edge confirmation is nearly zero** (1 of 9) even though the
   mathlib-side structural dependency is massive (29,995 edges). Textbook
   citations are theorem-level; mathlib's reuse is typeclass-level. The one
   confirmation survives only through an additive/multiplicative sibling
   realization that the frozen alignment doesn't even list — which says the
   residual signal lives in notation-level machinery, not theorem-level reuse.
   The map of mathematics these data produce is *not* the textbook's map, and
   the difference is architectural, not accidental.
3. **31/31 lean checks verify** — far better than group theory's first-pass
   rate. Partly the witness modes doing their job, partly ring theory in
   mathlib being more instance-driven (the EuclideanDomain→PID→UFD chain
   resolves, so the whole chain verifies at once), partly nothing: exact?
   still failed on construction-valued goals exactly as it did for groups.
4. **Eisenstein and Gauss verified by exact? directly** — the strongest single-
   command verifications in the project so far, and only possible because of
   the scope extension in §1.
5. **The structural detector's exact null** — real top-1 equal to the null
   *mean* to four decimals — is the cleanest null result imaginable. Degree
   sequences are all the signal neighbourhood signatures have at this scale.

## 6. Ring theory acceptance artifacts

- `data/alignment/rings_v1.1/alignment.jsonl`: 170 rows — 92 exact, 6
  reformulated, 2 more_general, 70 none (of which ~50 are worked examples,
  auto-none as in group theory). Validations: 0 A1/A2/A3 violations, 3
  documented definitional exemptions.
- lean: 19 verified_full + 11 verified_partial; 25 not_formalised with reasons;
  every verified row records its lemma or witness (A1).
- `review/alignment_sample_ring.md`: 40 items, seed 20250615, sha256-pinned to
  the frozen alignment (`0d3cfaf3…`), staleness enforced by test. **Ready for
  independent review — verdicts not filled in**, per the ground rules.
- 17 ring tests + 9 group v3.1 tests pass, including pipeline byte-reproduction
  of the frozen group outputs.
