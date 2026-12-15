# Findings, Brief 2: concepts, alignment and scoring

## Headline

Question: how much of mathlib's real dependency structure did the Judson
extraction recover? Answer: **a substantial, statistically decisive fraction —
but less than half, and the missing half is structured, not random.**

Metric 1 (for each Judson concept edge among the 138 aligned concepts, does a
mathlib concept path exist?) and the null baseline (same source concepts,
random targets earlier in the book, matched out-degree, fixed seed):

| metric                                | real    | null baseline |
|---------------------------------------|---------|---------------|
| mathlib path of length 1 exists       | **37.8%** | 6.2%        |
| length ≤ 2                            | **38.7%** | 6.9%        |
| length ≤ 3                            | **38.7%** | 6.9%        |
| metric 2: mathlib direct edges Judson has | **20.8%** | 3.0%    |

The real extraction beats the null model by a factor of ~6 on both metrics, so
the agreement is not an artifact of mathlib's density. Two qualitative facts
stand out:

1. **Hop depth saturates at 2.** Almost everything a 3-hop path confirms is
   already confirmed by a direct edge. The lifted concept graph is dense enough
   that "reachable within 3 hops" is barely stronger than "directly dependent".
   The hop-1 number is the honest one.
2. **Agreement is real but far from total.** 62% of aligned Judson concept
   edges have no mathlib path at all, and 79% of direct mathlib concept edges
   are absent from the extraction. The disagreement catalogue below shows this
   is mostly *not* extraction error.

## Part 0: blind self-check — skipped

`ANTHROPIC_API_KEY` is not present in `.env`, so the independent `api`-backend
extraction was not run. The agent-authored extraction remains the only one;
the 26/26 xref recall number from Brief 1 stands with its documented caveat
(it largely measured name resolution, not discovery). This is the most
important open measurement: the infrastructure (pluggable backend, cache,
prompt versioning) is ready for it.

## Where the agreement lives (breakdowns, metric 1, merged adjacency, ≤3 hops)

**By relation.** The expectation from the brief is confirmed strongly:

| judson edge type | mathlib path exists (hop 1) | null |
|---|---|---|
| statement_uses (198 edges) | **48.5%** | 5.6% |
| proof_uses (223 edges)     | **22.9%** | 5.8% |

Statement dependencies agree twice as well as proof dependencies. Textbook
proofs follow pedagogical routes; mathlib proofs follow whatever route the
library factored best. (Cross-check: statement edges confirmed via mathlib
*proof* adjacency, 42.4% — the mathlib proof graph also carries much of the
statement structure.)

**By provenance.**

| provenance | total | confirmed ≤3 | rate |
|---|---|---|---|
| llm  | 409 | 163 | 39.9% |
| xref | 12  | 0   | **0.0%** |

The xref 0% is real, and it is one of the most interesting results of this
brief. All 12 xref-provenance concept edges are explicit cross-references
inside *proofs* (Burnside citing the stabilizer-conjugacy lemma, the coset
theorems citing the coset-equality lemma, and so on) — and they are exactly
the textbook's proof-route dependencies, the places where the author chose a
route mathlib does not share. The extraction is not wrong about them (they are
ground-truth xrefs!); mathlib simply proves these results differently. In
other words: **explicit proof citations in a textbook are a near-perfect
anti-predictor of mathlib dependency**. Sample sizes are small (only 12 xref
edges survive concept lifting among aligned concepts — most xrefs are
intra-concept or hit unaligned blocks), so treat the exact 0% with care, but
the direction is clear.

**By chapter** (rate confirmed ≤3 hops): homomorph 58%, normal 52%, cyclic
49%, cosets 48%, actions 47%, permute 34%, struct 31%, isomorph 23%, sylow
22%, groups 7%. The pattern is legible: chapters whose content is
theorem-shaped (isomorphism theorems, normal subgroups) align well; chapters
whose mathlib treatment is most reformulated (Sylow theory through `Sylow`
subgroup machinery, the structure theorem through module theory, the early
definitional noise of `groups`) align worst. The `groups` chapter rate is over
only 14 edges and dominated by noise-floor dependencies, so don't read much
into the exact number.

**By alignment label** — the labels carry signal:

| target label | total | rate |
|---|---|---|
| exact         | 237 | 51.5% |
| more_general  | 46  | 30.4% |
| reformulated  | 133 | 19.6% |
| more_specific | 5   | 20.0% |

Edges into exactly-aligned concepts confirm at 2.6× the rate of reformulated
ones. Partly this is real (reformulated concepts genuinely sit in different
dependency structure) and partly it is circular (a reformulated alignment is
often a *thin* one — the realization doesn't carry the dependency, so nothing
can confirm). The disagreement catalogue separates these where it matters.

**By extraction confidence**: high confidence (≥0.9, 389 edges) confirms at
41.1%; mid confidence (0.7–0.9, 32 edges) at 9.4%. The model's confidence is
informative — low-confidence edges are mostly noise-floor and should be
treated as such downstream.

**v1 vs v2** (did the order-sense fixes help?): v1 38.0%, v2 37.8% at hop 1 —
a slight *decrease*, within noise. Honest reading: the 8 re-pointed
order-sense edges were correct as a matter of accuracy (they now point at the
concept the text actually means), but they do not improve mathlib agreement,
because the misattributed edges were noise-floor edges to the group-order
concept, and noise-floor edges are unconfirmable either way. The value of the
v2 fixes is correctness of the artefact, not score improvement; we report this
plainly rather than claiming a win.

## What extraction misses (metric 2)

Of 707 direct mathlib concept edges among aligned concepts, Judson has 20.8%
(null: 3.0%). By relation: statement edges 27.2%, proof edges 14.4%. Mathlib
is much denser than any textbook presentation — every definition carries its
typeclass scaffolding, every construction its definitional dependencies — so
most of these misses are *expected*. The disagreement catalogue confirms this:
the dominant category is `trivial_omitted`.

## The disagreement catalogue (40 hand-classified pairs)

Full data in `data/scores/disagreement_catalogue.json`. Category distribution:

| category | count | meaning |
|---|---|---|
| trivial_omitted | 14 | typeclass/ambient dependencies no textbook cites (`X → group`, finiteness instances) |
| different_proof_route | 11 | both sides correct; mathlib proves it another way (orbit-stabilizer as a bijection, McKay's proof of Cauchy, sign via `signAux`) |
| alignment_error | 9 | the realization is too thin or collapsed (two concepts sharing one declaration; class-instance realizations for theorem concepts) |
| generality_artifact | 5 | mathlib's version lives at a more general level (monoid-level cancellation, `IsConj` through units, Euler via generic finite groups) |
| extraction_error | **1** | the commutator subgroup definition says "subgroup generated by…" and no generation edge was extracted — and even this one is borderline-trivial |

**The headline finding of this brief is in that table.** Of the 40 sharpest
disagreements between the two graphs, exactly one is a plain extraction error.
The Brief-1 worry — that LLM extraction noise would dominate the comparison —
is not what the data shows. Instead, disagreement is dominated by (a)
dependencies mathlib has that no textbook ever writes down, (b) genuinely
different proof routes, and (c) alignment thinness, which is a problem in the
concept layer rather than in the extraction.

Notable individual cases:

- `conjugate-elements → group-of-units` (generality_artifact): mathlib defines
  conjugacy for monoids as `∃ u : Units M`, so conjugacy literally depends on
  unit machinery. No textbook will ever write that down. There is a family of
  these invisible-in-principle dependencies.
- `orbit-stabilizer-theorem → lagrange-theorem` (different_proof_route):
  Judson proves orbit-stabilizer by Lagrange counting. Mathlib proves the
  *bijection* directly and never divides. Same theorem, disjoint dependency
  structure. This is the canonical example of why proof agreement is low.
- `cancellation-laws → group` (generality_artifact): mathlib cancellation is
  monoid-level, so it doesn't depend on `Group` at all. Textbook edges into
  ambient structure are systematically unconfirmable — the concept layer
  correctly forbids result concepts from using ambient structure as
  realizations, but the same issue survives inside legitimate notion concepts.

## Failure modes of the concept layer itself

The `alignment_error` entries expose a real limitation. When two Judson
concepts both realize to the *same* mathlib declaration (the stabilizer
concept and the stabilizer-conjugacy lemma both landing on
`MulAction.stabilizer`; prime-order-cyclic and its isomorphism-theoretic
restatement both on `isCyclic_of_prime_card`), the dependency between them
becomes structurally invisible — a node cannot edge itself. 9 of 40
disagreements are of this kind. A richer concept layer would split these by
finding the actual lemma-level declarations (where they exist) rather than
falling back on the shared definition. This is the highest-value improvement
available on the alignment side.

## Honest gaps in the alignment (as designed, not as failure)

- **No composition series / Jordan–Hölder**: does not exist in in-scope
  mathlib at the pinned commit. All related concepts are `none`.
- **Matrix groups** (GL₂, SL₂, O(2), symmetries): entirely outside the scoped
  modules (they live in `Mathlib/LinearAlgebra`). Honest scope gap.
- **Coset functions** (`leftCoset`/`rightCoset`): not declarations in scope;
  coset *concepts* are aligned through the quotient construction where
  possible, marked `none` otherwise.
- **Euler's theorem in full**: `pow_card_eq_one` is the generic group-theory
  content; the totient-specific statement lives in `ZMod` machinery outside
  scope.
- 4 of 102 example blocks carry dependency weight; the rest are computations
  and were aligned `none` by construction. This is why so few example concepts
  participate in scoring.

## Ideas for the Brief-1 extraction prompt (out of scope to implement)

1. **Drop the noise floor explicitly.** Low-confidence edges into primitive
   notions (`group`, `binary-operation`, `finite-group`) are never confirmable
   and dilute every metric. The prompt should say: do not cite the definitions
   of group/binary operation/finiteness unless the proof *uses a property* of
   them.
2. **Ask for the generating-set relationship.** The one clear extraction error
   in the catalogue is a missed "generated by" link. The prompt's candidate
   summaries could flag closure/generation notions.
3. **Separate definitional hypotheses from citations.** "Let G be a finite
   abelian group" is not a dependency on the finiteness concept in the
   textbook sense; the prompt should say so, since mathlib *does* model these
   as edges and metric-2 comparisons otherwise skew.
4. **Multi-sense terms need disambiguation context.** The order-sense
   conflation survived into v1 because candidates were listed by term name
   only. One-line summaries per candidate already helped; including the
   defining *sentence* would help more.

## Reproducing

```
python -m extract.scoring.score      # writes data/scores/, ~2 seconds
python -m pytest tests/test_brief2.py -q
```

All inputs are committed (concept specs, alignment answers, caches); the
pipeline is deterministic (null-model seed 20240502, fixed ordering).
