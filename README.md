# Math Atlas

> **Track note (2026-12-23, gt-brief-01; updated 2026-12-27, gt-brief-12).**
> This repository (`maths2`, remote `mapematics-gt`) is the
> **group-theory-paper track**, forked from `mapematics` at master `c6721a0`.
> The Sophie Germain sieve track is a **frozen snapshot** here: it continues
> in the upstream repository and is never edited in this one. Conversely the
> group-theory development is fossilised upstream: all group-theory work
> happens here. The mission of this track was the paper *A sharp bound for
> sums of element orders in non-nilpotent groups of odd order* — first
> closing its last honesty gap (the two cited-but-unformalised dependencies
> of Corollary 2), then bringing the expository proof sketches to specialist
> standard. (The paper is now titled *Sums of element orders,
> supersolvability and nilpotency in groups of odd order*; its numbering has
> changed, and references to its results below use the numbering of the time
> unless they say otherwise.)
> **Both halves are complete as of `gt-brief-12`**; the per-brief
> account is under "How the repository got here" below. This track's briefs
> are `specs/gt-brief-*.md` with tags `gt-brief-NN`, a namespace disjoint
> from the upstream `math-atlas-brief-*` series. Cross-pollination between
> the two repositories is by manual cherry-pick only. The rest of this README
> is the upstream snapshot and describes the shared history accurately;
> where its "current status" speaks of the sieve, that is the frozen
> snapshot.

Math Atlas began as a concept-dependency-graph project: a Lean/mathlib
ground-truth graph and textbook extraction graphs sharing one schema, aligned
and scored against each other. It has since developed into a broader
computational mathematics repository whose current centre of gravity is the
machine-checked `lean/PsiQ2` development:

1. sharp bounds for sums of element orders in groups of odd order that are
   not supersolvable, or not nilpotent; and
2. a completely explicit, formalised Selberg-sieve upper-bound package for
   Sophie Germain primes.

The original atlas pipeline, data products, viewer, and negative/positive
experimental results remain in the repository and are summarised below.

## Current status

The latest frozen brief of the fossilised sieve snapshot is **Brief 80**, the linear sieve, part 4: the constant
`A = 2e^γ`, and the match with the registered closed forms. The proof of the
linear sieve is in progress: Rosser's weights (Brief 77), the functions `f_n`
(Brief 78), the functions `𝔽`, `𝕗` (Brief 79) and the constant `2e^γ` with the
closed forms (Brief 80) are machine-checked, unconditionally, and
`linearSieve_obligation` remains open. Its local tag is `brief-80`; tags are
pushed after independent review. (The group-theory track's own development
is frozen at **`gt-brief-21`** — see the track note above and the gt-track
record below.) The one-page
summary of what is proved, what is conditional and on which named
hypotheses, and which Lean declaration backs each numbered result of the
Sophie Germain paper is **[`docs/STATUS.md`](docs/STATUS.md)**. Its lists of
hypotheses come from the machine-checked obligation audit
(`lean/PsiQ2/OBLIGATIONS_baseline.txt`).

In brief:

- **Unconditional.** The sharp `ψ′` bounds for non-nilpotent groups of
  odd order.
  Explicit upper bounds for Sophie Germain primes, down to
  `piSG x ≤ 46·x/(log x)²` for every `x ≥ 2`. Brun's lower bound for sieve
  survivors (`sg_brun_lower_bound_exp_two`), which is not a `piSG` bound and
  not a statement about bounded almost-primes. The additive, character and
  coprime large sieves, Perron's lemma, the type-II estimate (Theorem 26.6),
  Vaughan's identity with Corollary 26.7, and the type-I bounds (Theorem 26.2,
  Corollary 26.3). The case `κ = 0` of Koukoulopoulos' Theorem 13.2, through
  his Exercise 14.8.
- **Conditional.** The Bombieri–Vinogradov theorem for `Λ` is machine-checked
  conditional on the Siegel–Walfisz theorem alone, which is not proved here
  and is ineffective. Three of the
  Chen chain's distribution obligations for `2p + 1` now follow from
  Siegel–Walfisz; the chain still assumes the linear sieve (the missing
  span) and the switched-sums distribution (non-concentration is proved,
  its instance being degenerate). Conditional on Siegel–Walfisz,
  infinitely many primes `p` have `Ω(2p + 1) ⩽ 7`: a known result, far
  weaker than Chen's theorem, and the project's first lower bound for
  primes rather than sieve survivors. Chen's constant comparison is
  machine-checked as `M(1/1000) ⩾ 1/100`; it is unconditional, but by itself
  it does not prove the weighted sum positive, since the linear sieve and the
  switched sums are still needed. The linear sieve is registered as a single named
  obligation faithful to GSM 203 p. 202 (not proved); with it and
  Siegel–Walfisz, the main and small terms of Chen's sum are bounded with
  the constants of that margin. Chen's argument for `2p + 1` is
  machine-checked end to end conditional on two classical theorems, the linear
  sieve and Siegel–Walfisz, neither proved here; it is a known result
  formalised, not a new one.
- **Every `piSG` endpoint is an upper bound.** The Sophie Germain conjecture
  is open, and nothing here is evidence for it.

The per-brief account of how this state was reached, formerly kept in this
section, is in [the status record](#status-record-briefs-3767) under "How
the repository got here".

### Formal verification status

- Lean toolchain: `leanprover/lean4:v4.36.0`
- mathlib: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- `lean/PsiQ2/check.sh` scans for forbidden proof artifacts, builds the full
  `PsiQ2` library, checks frozen statement fingerprints for Briefs 21–42, 44,
  45, 47–54, 56, 57 and 60–76, runs the axiom audit and the proof-term
  closure check, checks the documentation links
  (`tools/check_doc_links.py`), and compares the obligation audit with its
  baseline (`lean/PsiQ2/OBLIGATIONS_baseline.txt`).
- The principal endpoints report only Lean's standard axioms:
  `propext`, `Classical.choice`, and `Quot.sound`.
- `PsiQ2.Blueprint` is not imported by the rest of the library and currently
  contains no theorem or incomplete proof.

## Machine-checked results: sums of element orders

For a finite group `G` of order `n`, `ψ(G)` is the sum of the orders of its
elements and `ψ′(G) = ψ(G)/ψ(C_n)`. The main formalised results include:

- **Sharp `q = 3` theorem.** If `G` has odd order, smallest prime divisor `3`,
  `9 ∣ |G|`, and `G` is not nilpotent, then `ψ′(G) ≤ 679/2623`. Equality holds
  exactly for `(C₇ ⋊ C₉) × C_m` with `(m,63)=1`, where `C₉` acts on `C₇`
  with kernel of order `3`. Lean endpoints include `PsiQ2.main_sharp`.
- **Sophie Germain case.** For every prime `q` with `2q+1` prime, the
  corresponding sharp bound and equality classification are formalised
  uniformly as `sophieGermain_sharp` and `sophieGermain_attained`. These are
  conditional on the primality of the particular `q` and `2q+1`; they do not
  assert that infinitely many such primes exist.
- **Small exceptional cases.** Sharp classifications are formalised for
  `q = 7`, `q = 13`, and `q = 17`.
- **General-`q` theorem.** For every odd prime `q` and every `k ≥ 1`, the
  sharp bound and equality classification for non-nilpotent groups of odd
  order with smallest prime divisor `q` and `qᵏ ∣ |G|` are proved as
  `generalQ_sharp_pow`; the case `k = 2` was proved first, as
  `generalQ_sharp`. The bound is the maximum over two explicit
  semidirect-product families (`exists_powConfigMax`), and there is no other
  hypothesis on it. Which family attains the maximum, and whether ties occur,
  is treated only for `k = 2`.
- **Exact supersolvability threshold.** For every odd prime `q`, the largest
  `ψ′(G)` over the solvable groups of odd order with smallest prime divisor
  `q` that are not supersolvable, with all groups that attain it
  (`supersolvable_threshold`, `exists_threshold_attained`). For `q = 3` the
  value is `271/3647` (`supersolvable_threshold_three`). Solvability is a
  hypothesis, because the Feit–Thompson theorem is not in the pinned mathlib.
- **The threshold when `2q − 1` is prime.** If `q` is an odd prime with
  `2q − 1` prime, the maximum above is `ψ′(C_{2q−1}² ⋊ C_q)`, attained only by
  `(C_{2q−1}² ⋊ C_q) × C_m` with `(m, q(2q−1)) = 1`
  (`supersolvable_threshold_two_mul_sub_one`), again for solvable groups in
  Lean.
- **Fitting length at most two.** A finite group with `ψ′(G) > 67/301` is metanilpotent (`metanilpotent_of_lt_psi`), and the only groups with `ψ′(G) ≥ 67/301` that are not are `S₄ × C_m` with `(m, 6) = 1` (`mulEquiv_perm_four_prod_of_le_psi`). There is no other hypothesis and no restriction to odd order. A short draft note is `paper/fitting-length-note.docx`. It has had internal review only: no specialist review, and no MathSciNet or zbMATH search.
- **The nilpotency criterion machine-checked.** The paper's Corollary 5
  (Corollary 2 or 3 in earlier drafts) — every group of odd order with
  `ψ′(G) > 85/301` is nilpotent — is assembled from its machine-checked
  inputs as `hlmCorollary2Statement_proved`, and proved a second time from
  the case `k = 1` above as `oddNilpotencyCriterion_of_pow`. No part of it
  rests on a cited but unformalised input.
- **The `7/11` theorem and the unscoped inequality.** Theorem 3, Theorem 1
  and Proposition 2 of the exact-upper-bound paper (arXiv:1610.03669) are
  machine-checked, and with them the inequality of Herzog–Longobardi–Maj for
  **all** finite groups (`thm9Statement_proved`). The inequality content of
  the variable-`q` papers beyond what the corollary consumes — Theorem A
  part (2) at `q > 3` and Corollary B's uniform numerals — is also
  machine-checked (`hlmTheoremAQGt3IneqStatement_proved`,
  `hlmCorollaryBIneqStatement_proved`); the equality classifications at
  `q > 3` are not, and nothing in the paper consumes them.
- **Arithmetic input (no longer needed).** The sharp theorem once needed a
  lower bound for `c(q)`, the maximum at `k = 2`. `generalQ_sharp`
  (gt-brief-14) and `generalQ_sharp_pow` (gt-brief-15) have no such
  hypothesis. Two sufficient conditions for the earlier route remain
  formalised. The index condition `(IC)` — the least prime `p ≡ 1 (mod q)`
  is at most `(q−1)^2` — is certified in Lean through `q ≤ 10^4` and by external computation through
  `q ≤ 10^8`. The weaker second-family witness condition — some prime
  `p ≤ q²/2` has a prime divisor `ℓ > q` of `p − 1` — is machine-checked as
  an interface (`generalQ_sharp_of_largeFactorWitness`; Proposition 9′ of an
  earlier draft as `tau_lt_configMax_of_secondFamilyWitness`), certified by
  exact computation for every prime `13 ≤ q ≤ 10^8`, and follows for every
  sufficiently large `q` from published large-prime-factor theorems that are
  **not** formalised here (explicitly for `q²/2 ≥ exp(exp(13.47))`). The
  finite intermediate range is open, and so is whether `(IC)` holds for every
  prime `q ≥ 5`; the sharp theorem depends on neither.
- The same development formalises the needed Amiri–Jafarian Amiri–Isaacs input,
  HLM Lemma 2.4, and the relevant structure theorem for groups with a cyclic
  subgroup of prime index, rather than treating them as black-box assumptions.

Paper draft: `paper/Sharp bound sums of element orders odd order.md`.
The module map is in `lean/PsiQ2/ARCHITECTURE.md`.

## Machine-checked results: finite connected quandles (conditional)

A finite connected quandle with more than one element, whose translations each move `s` points, has `|Q| ≤ (s + 2)(s + 4)/8`, with equality exactly for the transposition quandles of `S_m` (`m ≥ 3`) and the 4-cycle quandle of `S_4` (`PsiQ2.Quandle.connected_quandle_bound`). The Lean theorem is **conditional** on four hypotheses: Liebeck–Saxl (which rests on the classification of finite simple groups), Whiston, and two GAP checks (`scripts/quandle/`). The originals of the two papers were not read. A short draft note is `paper/quandle-size-note.docx`. Internal review only; no specialist review, and no MathSciNet or zbMATH search.

## Machine-checked results: Sophie Germain upper-bound sieve

`piSG x` counts primes `p ≤ x` for which `2p+1` is also prime. The repository
formalises local admissibility, the positive singular product, truncated
optimal Selberg weights, exact congruence remainder estimates, denominator
bounds, survivor-structure bounds, an explicit prime-modulus Brun–Titchmarsh
input, and reciprocal summability.

Current proved explicit upper bounds include:

| range | proved bound | principal endpoint |
| --- | ---: | --- |
| all `x ≥ 2` | `piSG x ≤ 46 x/(log x)^2` | `piSG_le_46_of_two_le` |
| all `x ≥ 2` | `piSG x ≤ 50 x/(log x)^2` | `piSG_le_50_of_two_le` |
| all `x ≥ 2` | `piSG x ≤ 55 x/(log x)^2` | `piSG_le_55_of_two_le` |
| all `x ≥ 2` | `piSG x ≤ 59 x/(log x)^2` | `piSG_le_59_of_two_le` |
| all `x ≥ 2` | `piSG x ≤ 60 x/(log x)^2` | `piSG_le_60_of_two_le` |
| all `x ≥ 2` | `piSG x ≤ 64 x/(log x)^2` | `piSG_le_64_of_two_le` |
| all `x ≥ 2` | `piSG x ≤ 84 x/(log x)^2` | `piSG_le_84_of_two_le` |
| all `x ≥ 2` | `piSG x ≤ 100 x/(log x)^2` | `piSG_le_100_of_two_le` |
| all `x ≥ 2` | `piSG x ≤ 110 x/(log x)^2` | `piSG_le_110_of_two_le` |
| all `x ≥ 2` | `piSG x ≤ 150 x/(log x)^2` | `piSG_le_150_of_two_le` |
| all `x ≥ 2` | `piSG x ≤ 200 x/(log x)^2` | `piSG_le_200_of_two_le` |
| all `x ≥ 2` | `piSG x ≤ 20000 x/(log x)^2` | `piSG_le_20000_of_two_le` |
| `x ≥ 2^99` | `piSG x ≤ 28 x/(log x)^2` | `piSG_le_28_of_two_pow99_le` |
| `x ≥ 2^99` | `piSG x ≤ 30 x/(log x)^2` | `piSG_le_30_of_two_pow99_le` |
| `x ≥ 2^99` | `piSG x ≤ 40 x/(log x)^2` | `piSG_le_40_of_two_pow99_le` |
| `x ≥ 2^99` | `piSG x ≤ 48 x/(log x)^2` | `piSG_le_48_of_two_pow99_le` |
| `x ≥ 2^128` | `piSG x ≤ 40 x/(log x)^2` | `piSG_le_40_of_two_pow128_le` |
| `x ≥ 2^99` | `piSG x ≤ 80 x/(log x)^2` | `piSG_le_80_of_two_pow99_le` |
| `x ≥ 2^160` | `piSG x ≤ 28 x/(log x)^2` | `piSG_le_28_of_two_pow160_le` |
| `x ≥ 2^160` | `piSG x ≤ 28 x/(log x)^2` | `piSG_le_28_of_two_pow160_le_family` |
| `x ≥ 2^160` | `piSG x ≤ 40 x/(log x)^2` | `piSG_le_40_of_two_pow160_le` |
| `x ≥ 2^256` | `piSG x ≤ 30 x/(log x)^2` | `piSG_le_30_of_two_pow256_le` |
| `x ≥ 2^512` | `piSG x ≤ 24 x/(log x)^2` | `piSG_le_24_of_two_pow512_le` |
| `x ≥ 2^1024` | `piSG x ≤ 20 x/(log x)^2` | `piSG_le_20_of_two_pow1024_le` |

The full constants table, covering every public `piSG_le_*` declaration
with its range and proof route, is in `docs/sophie_germain_notebook.md`.

Other unconditional consequences include the big-O/existential forms,
`piSG_isLittleO_primeCounting`, and convergence of the sum of reciprocals of
Sophie Germain primes (`summable_inv_sophieGermain`). The older
`piSG_le_8000_of_two_pow99_le` and `piSG_le_forty_of_sgSharperX0_le` endpoints
remain frozen for provenance, although sharper rows above supersede them.

**Scope caveat:** this is upper-bound work only. The repository does not prove
`SGInfinite`, any lower bound for `piSG`, or the Hardy–Littlewood/Bateman–Horn
asymptotic. The parity problem and the gap to Chen-type lower-bound machinery
are documented rather than glossed over.

Reading guide: `docs/sophie_germain_notebook.md`. Paper draft:
`paper/Sophie Germain primes and the arithmetic input.md`. Reusable-sieve
notes are in `docs/mathlib_readiness.md`.

## How the repository got here

### Briefs 1–7: concept dependency graphs, alignment, and prediction

The original stage-1/2 pipeline extracted and aligned mathematical concept
graphs:

- **mathlib group-theory graph:** 28,676 nodes / 713,763 edges in the default
  noise-filtered export; 45,384 nodes / 1,227,722 edges in the full export.
- **Judson textbook graph:** 373 nodes / 731 edges across the initial group
  theory extraction.
- **Concepts and alignment:** 346 initial concepts, exact/reformulated/
  generalized alignment categories, and null-corrected confirmation scores.
- **Ring, field, Galois, vector-space, and Ernst replication:** four-discipline
  merged concept layer, cross-book tests, analogy/correspondence detectors,
  and Lean faithfulness checks.
- **Discovery predictions:** pre-registered frozen prediction lists, Lean
  outcomes, disproofs, and ill-formedness decomposition.

The detailed contemporary writeups are `docs/findings.md` through
`docs/findings-7.md`; the schema is `docs/schema.md` and the decision log is
`docs/decisions.md`.

Edges point from dependent to dependency: **`src` depends on `dst`**, with
`statement_uses` distinct from `proof_uses`.

### Briefs 8–13: controlled generalisation and counterexample testing

This phase replaced informal discovery claims with pre-registered tests:

- frozen generalisation operators, candidate lists, search spaces, and
  equal-effort comparison protocols;
- harness-logged proof/refutation positions, machine-verified counterexamples,
  absence-claim procedures, and regression checks;
- automatic counterexample censuses and enforced-effort agent tiers;
- independent scoring and corrections documents for each stage.

The main records are `docs/findings-8.md` through `docs/findings-13.md`,
`docs/findings-*-corrections.md`, `data/generalise*/`, and
`review/independent_scoring/`.

### Briefs 14–16: finite-group invariant atlas and stress tests

The focus moved to finite-group invariants:

- invariant tables for all 7,012 groups of order at most 255 and a frozen
  stratified sample of 8,747 groups of orders 256–2000;
- guided and blind conjecture-generation arms with frozen budgets and seeds;
- infinite-family stress tests designed to falsify thresholds extrapolated
  from small groups;
- explicit GAP witnesses showing that several plausible threshold statements
  fail outside the sampled range.

This programme isolated the residual non-nilpotent odd-order `q²` problem that
became the `PsiQ2` formalisation. See `docs/findings-14.md` through
`docs/findings-16.md`, `conjecture/`, and `data/threshold_atlas/`.

### Briefs 17–28: the `ψ′` proof and general-`q` classification

These briefs built the reusable Lean layers now under `lean/PsiQ2`:

- general element-order arithmetic and coprime-action machinery;
- the HLM prime-index structure input and Lemma 2.4 from first principles;
- the sharp `q = 3` theorem and equality characterisation;
- parametric bounds and equality classifications;
- Sophie Germain, `q = 7/13/17`, and general-`q` framework instances;
- the weakened index condition `(IC)`, tie-separation analysis, extremal-family
  transition rules, and explicit certificates.

The consolidated paper draft is `paper/Sharp bound sums of element orders odd
order.md`.

### Briefs 29–42: explicit Sophie Germain sieve

These briefs built and sharpened the analytic-number-theory track:

- local admissibility and congruence-root counting;
- truncated optimal Selberg weights and finite sieve error estimates;
- the first explicit `x/(log x)^2` upper bounds and reciprocal convergence;
- survivor almost-prime structure, arithmetic-progression sieves, explicit
  Mertens bounds, and prime-modulus Brun–Titchmarsh estimates;
- full-population companion-factor interval bounds;
- rough-companion and hyperbola denominator estimates;
- dyadic threshold refinement, fixed-level interval covers, and the current
  constants table above;
- the Brief 36 discrete telescoping denominator chain, the clean even-part
  induction valid for every dyadic level, and the resulting `48`/`40`
  fixed-interval covers;
- the Brief 37 small-range counting bounds and the all-range constants
  `200`, `150`, `110` and `100` valid for every `x ≥ 2`, assembled from the
  counting bounds below a dyadic cutover, fixed clean dyadic intervals in the
  middle range, and the `48` threshold above `2^99`;
- the Brief 38 rewiring of the `2^160` tail through the clean denominator
  bound, after which the proof-term closure of each all-range endpoint uses
  only the elementary discrete route (verified by
  `scripts/sg_closure_check.lean`, wired into `check.sh`); the older Brief 34
  proof is preserved as `piSG_le_40_of_two_pow160_le_fallback`;
- the Brief 39 exact-`p` denominator refinement at `p = 2, 3` (leading
  coefficient `1/4 → 1/3`, entirely discrete), giving the all-range constant
  `84` and the large-range constant `40` at `2^99`;
- the Brief 40 sharper divisor remainder `S6(y) ≤ y·Q₆(log y)` valid for
  every `y ≥ 1`, the all-range constant `64` (intermediates `70`, `80`), the
  refined `2^160` tail at `28`, and the large-range constant `30` at `2^99`;
- the Brief 41 small-range cutover re-optimisation around the mod-210 bound
  `piSG x ≤ x/14 + 79/14` (all-range constant `59`, intermediate `60`) and
  the denominator loss-ladder analysis;
- the Brief 42 power-of-two-and-three family — the exact factored capture of
  nonsquarefree denominator mass with no interval machinery — the positive
  linear coefficient `c1 ≈ 1.1327`, the all-range constant `46`
  (intermediates `50`, `55`), the large-range constant `28` already at
  `2^99`, and the `2^160` tail re-proved at `28` with coefficient `1/3`.

### Briefs 43–48: consolidation and the lower-bound track

- Brief 43 was a consolidation brief — documentation cleanup, the verified
  fact sheet (`docs/sg_paper_facts.md`), and the paper update — with no new
  mathematics.
- Brief 44 mapped the shortest credible route to a Chen-type almost-prime
  theorem (`docs/sg_lower_bound_route.md`) and machine-checked the finite
  combinatorial heart of Chen's weighting argument plus the conditional
  architecture isolating exactly where the deep analytic inputs would enter.
- Brief 45 machine-checked Brun's pure lower-bound sieve in dimension 2 with
  no analytic input: the unconditional survivor-count lower bound at exponent
  `16` and its omega corollaries (`docs/sg_brun_sieve.md`).
- Brief 46 was a research and audit brief assessing the external LeanPool
  linear-sieve formalisation (`docs/sg_extern_linear_sieve.md`).
- Brief 47 replaced the prime-reciprocal input with a self-contained explicit
  bound at leading constant exactly `1`, recovering the classical Brun rate —
  exponent exactly `2` — unconditionally
  (`docs/sg_mertens_refinement.md`).
- Brief 48 decomposed the monolithic `ChenWeightedSieveInput` hypothesis into
  a machine-checked map of the Chen bridge: every analytic obligation named at
  the granularity the literature uses it, the weighted-sum decomposition
  machine-checked as finite algebra, and the squarefull-exception count proved
  unconditionally by elementary counting — the brief's one unconditional
  theorem. The missing linear-sieve span is a typed named gap, not a hidden
  hypothesis; conditional throughout, no Chen-type theorem claimed
  (`docs/sg_chen_bridge.md`). The corrective addendum Brief 48a resolved the
  degenerate-decomposition question in the well-factorable definition —
  verdict (A): the pointwise bound is automatic, machine-checked as the
  pinning theorem.


### Status record, Briefs 37–67

Until Brief 68 the "Current status" section above held a running account,
one or two sentences per brief. Brief 68 moved it here unchanged. Its first
sentence dates from Brief 50 and is no longer current; the current state is
in `docs/STATUS.md`.

Current frozen research tag: **`brief-50`**. Brief 37 proved the all-range
upper bounds `piSG x ≤ C x/(log x)^2` for every `x ≥ 2` with constants
`C = 200, 150, 110, 100`, superseding the older uniform constant `20000`.
Brief 38 re-proved the large-range tail so that these all-range endpoints rest
on a single elementary route: the clean positive-coefficient dyadic
denominator bound `D(z,2^k) ≥ (log 2^k)^2/4 + (log 2^k)/2 + 2/5`.
Brief 39 sharpens the denominator input by keeping the exact local factors at
`p = 2` and `p = 3` instead of the lossy `τ(n)/n` comparison. The refined
dyadic bound, proved for every `k ≥ 2` when `2^k ≤ z`, is

```text
D(z,2^k) ≥ (log 2^k)^2/3 + f1·(log 2^k) + f0 − 4/2^k
```

with explicit constants `f1 ≈ −0.215`, `f0 ≈ 2.84`: the leading coefficient
rises from `1/4` to `1/3`, the exact factor at 3. The small coefficient-loss
analysis is in `docs/sg_denominator_study.md`. Brief 40 sharpens the
divisor-remainder input: the squarefree sum `S6(y) = Σ 6^{ω(d)}` over
`d ≤ y` is bounded by `y·Q₆(log y)` for every `y ≥ 1`, where
`Q₆(x) = x⁵/120 + 5x⁴/24 + 5x³/3 + 5x² + 5x + 1`, replacing the lossy
`y(log y + 1)⁵`; the proof is a discrete weighted-harmonic telescoping
induction on the number of convolution factors, with no integrals. The new
endpoints are the all-range constant `64` (with round intermediates `70` and
`80`), the large-range constant `30` already at `2^99`, and the refined
`2^160` tail at `28`. Brief 41 re-optimises the cover cutover around the
previously unused mod-210 small-range bound `piSG x ≤ x/14 + 79/14`: the
small range moves up to `2^39`, where the sieve pieces are cheaper, and the
all-range constant drops from `64` to `59` (with the round intermediate `60`)
with no new mathematics. Its loss-ladder analysis of the denominator —
exact tables, the missing-mass decomposition, and the capture arithmetic of
the uniform closed form — is in `docs/sg_loss_ladder.md`. Brief 42 captures
the nonsquarefree denominator mass directly: the family of integers
`2^a 3^b m` with `m` coprime to 6 and `rad(m) ≤ R` has radical at most `R`,
so its exact, fully factored `sgH`-sum lower-bounds the truncated Selberg
denominator with no interval machinery. The resulting closed form

```text
D(z,2^k) ≥ (log 2^k)^2/3 + c1·(log 2^k) + c0 − 28·2^(−k)·((k log 2)/9 + t1)
```

valid for `k ≥ 7` when `2^k ≤ z`, has a **positive** linear coefficient
`c1 ≈ 1.1327` (against the negative one of Brief 39). The all-range constant
drops from `59` to `46` (round intermediates `50`, `55`) at cutover `2^33`,
the large-range constant at `2^99` drops from `30` to `28`, and the `2^160`
tail is re-proved at `28` with the quadratic-only coefficient exactly `1/3`.
These are upper bounds only. Brief 43 was a consolidation brief (documentation
cleanup, the verified fact sheet, and the paper update) with no new
mathematics. Brief 44 was a research and architecture brief, not a theorem
brief: it mapped the shortest mathematically credible route from the existing
infrastructure to a Chen-type almost-prime theorem (`docs/sg_lower_bound_route.md`),
and machine-checked the finite combinatorial heart of Chen's weighting argument
together with the conditional architecture that isolates exactly where the deep
analytic inputs would enter. Brief 45 machine-checked Brun's pure lower-bound
sieve in dimension 2 with no analytic input anywhere: unconditionally, the
Sophie Germain sieve survivors up to `x` at the explicit level
`z(x) = exp(log x/(320·log log x))` number at least
`c·x·(log log x)^16/(log x)^16` for an explicit positive `c` and all large `x`
(`sg_brun_lower_bound`), with the corollary that unboundedly many `n` have
`Ω(n(2n+1)) ≤ 3840·log log n`. These are survivor counts, not `piSG` bounds and
not bounded almost-primes; the exponent `16` is forced by the project's crude
explicit prime-reciprocal input (`docs/sg_brun_sieve.md`). Every `piSG` endpoint
in this project remains an upper bound. Brief 46 was a research and audit brief
with no new mathematics: an assessment of the external LeanPool linear-sieve
formalization — what it contains, what it depends on, whether it can be trusted,
and what it changes for the tier-2 route (`docs/sg_extern_linear_sieve.md`).
Brief 47 replaced the crude prime-reciprocal input with a self-contained
explicit bound at leading constant exactly 1 (`Σ_{p≤n} 1/p ≤ log log n + C`,
machine-checked by elementary algebra alone), recovering the classical Brun
rate: unconditionally, the survivor count is at least
`c·x·(log log x)^2/(log x)^2` — exponent exactly 2 — at the same explicit
sieve level (`sg_brun_lower_bound_exp_two`), with the omega corollary
re-derived from the exponent-2 endpoint alone. Brief 45's exponent-16
theorems remain in place unchanged; the project carries both endpoints
(`docs/sg_mertens_refinement.md`). Brief 48 turned the monolithic
`ChenWeightedSieveInput` into a machine-checked map of the Chen bridge —
every obligation named, the weighted-sum decomposition and the exception
count machine-checked (the latter unconditionally), the missing linear-sieve
span a typed named gap — conditional throughout, no Chen-type theorem claimed
(`docs/sg_chen_bridge.md`). Brief 49 closed the exception-dominance blocker
unconditionally — an asymptotic comparison theorem, not a sieve result — and
specified the missing linear-sieve transformation without implementing any of
it (`docs/sg_l3_transformation.md`); the chain remains exactly as conditional
as before. Brief 50 machine-checked the additive large sieve inequality
unconditionally, at the relaxed constant `πN + Q²` rather than the sharp one — an
inequality about exponential sums, not a distribution estimate and not a Chen-type
result (`docs/sg_large_sieve.md`). Brief 51 was an audit brief — no theorem
proved — fixing the character-form transfer route, classifying the distribution
chain's reach (within classical large-sieve territory, with Siegel–Walfisz's
ineffectivity identified as the explicit-constants wall), and registering the
exact interface as unproved obligations (`docs/sg_character_large_sieve.md`). Brief 52 turned three of those obligations into theorems: the character large sieve at the same relaxed constant, the additive-to-character transfer as an explicit implication, and the conductor-reorganization bookkeeping — all exact finite algebra about character sums, nothing distributional. Brief 53 machine-checked the coprime reduction — the variance identity in exact classical form and the imprimitive expansion with its divisor-weight inequality — while the coprime large sieve itself remains open at the arithmetic inputs, the documented fracture point. Brief 54 machine-checked all of those arithmetic inputs at exact strength (`Σ r/φ(r) ≤ eR`, `Σ 1/φ(r) ≤ e(1+log R)`, `Σ τ² ≤ N(1+log N)⁴`, and the rest of the consumption table, all elementary and explicit); the coprime large sieve itself remains open at the assembly step. Brief 55 attempted that assembly and closed in documented fracture: the investigation proved that any arrangement through per-level divisor expansions carries an intrinsic logarithm, while the theorem itself is numerically confirmed at the exact `Q(Q+N)` shape — so the correct classical arrangement must work differently, and the project now reads it from the literature rather than reconstructing further (`docs/sg_character_large_sieve.md` §12). Brief 56 performed that literature extraction and found why no classical sieve proof of the variance form exists in any accessible source: the statement is elementary, provable in five lines of Cauchy–Schwarz with constant 1 — the Brief-55 fracture was an artifact of the character/dilation proof path. The re-fixed `q`-weighted target was registered as a `Prop` obligation in Brief 56 and **discharged in Brief 57**: `coprimeVarianceLargeSieve_holds` is machine-checked — an elementary inequality (finite Cauchy–Schwarz and the coprime-class partition, no sieve input anywhere in its proof), not a distribution estimate and nothing about primes in arithmetic progressions (`docs/sg_character_large_sieve.md` §13, `lean/PsiQ2/SophieGermain/LowerBound/CoprimeVarianceProof.lean`). Brief 58 extracted the deep half of the track as pure literature audit — no proof attempted, nothing machine-checked: the classical proof of the equidistribution-conditional part 2 exists in no accessible source (the mechanism lives only inside primes-specific applications), exactly one step is missing and named, everything else is extracted line by line or already machine-checked, and the frozen bilinear obligation is faithful but not consumable through any written proof — the re-scoping decision is with the reviewer (`docs/sg_character_large_sieve.md` §14). Brief 59 made that decision on evidence — audit only, no Lean contact: **the K-frame is adopted** — Koukoulopoulos' bilinear type-II machinery (whose sole non-elementary input is the machine-checked character large sieve) with convolution factorization defusing the dilation obstruction exactly, input pinned in restriction-aware well-factorable form; the Harper reconstruction was found structurally obstructed and the additive route killed in bounded tests (`docs/sg_character_large_sieve.md` §15). Brief 60 typed that interface as a compile-only contract — no proofs: the prime-convolved weight class, the 26.6 type-II formalization target, and the restriction-aware small-conductor analytic obligation, with the dependency map, the exact assembly audit, and the costing naming `typeIICharacterSum_obligation` as the first theorem provable without new analytic input (`docs/sg_character_large_sieve.md` §16). Brief 61 machine-checked the proof of Koukoulopoulos' Theorem 26.6 — the type-II character-sum estimate — in the form the proof arrangement gives: `typeIICharacterSum_holds_QsqrtM`, bracket `√(MN) + Q√M + Q√N + Q²`, explicit constant 150, sole non-elementary input the machine-checked character large sieve; a general-sequence inequality with no prime content, not a distribution estimate. The frozen `typeIICharacterSum_obligation` is not discharged — its bracket misread the source's vinculum extents and is very probably false as written; the corrected form is what the brief proves (`docs/sg_character_large_sieve.md` §17, `lean/PsiQ2/SophieGermain/LowerBound/TypeII.lean`). Brief 62 corrected the registration following the large-sieve precedent: `typeIICharacterSumCorrected_obligation` registered alongside the frozen one in `TypeIIBridge.lean` and discharged at the same explicit constant 150, the frozen obligation superseded — not discharged, very probably false on the reviewer's numerical evidence, erratum in `docs/corrections.md` — and the consumption re-audit at the true bracket found every site surviving, the 26.4+26.6 supply side verbatim intact (`docs/sg_character_large_sieve.md` §18). Brief 63 machine-checked Vaughan's identity, the dyadic decomposition of `Λ♭` and Koukoulopoulos' Corollary 26.7 at the explicit constant 1800 — exact algebra plus the general-sequence type-II engine, not a distribution estimate, with nothing about the distribution of primes following from it (`docs/sg_character_large_sieve.md` §19, `lean/PsiQ2/SophieGermain/LowerBound/Vaughan.lean`). Brief 64 machine-checked the other half — Koukoulopoulos' Theorem 26.2 and Corollary 26.3 with the trivial bound for `Λ≤U`, bounding the short pieces of Vaughan's identity in arithmetic progressions with explicit constants: elementary, valid for any coefficients of the stated size, saying nothing about primes in progressions by itself (`docs/sg_character_large_sieve.md` §20, `lean/PsiQ2/SophieGermain/LowerBound/TypeI.lean`). Brief 65 assembled the Bombieri–Vinogradov theorem for `Λ`, in the `Δ_Λ` form, conditional on the small-conductor input `smallConductorInput_obligation`, which is not proved; it discharges no Sophie Germain obligation and is no evidence toward the conjecture (`docs/sg_character_large_sieve.md` §21, `lean/PsiQ2/SophieGermain/LowerBound/BVAssembly.lean`). Brief 66 reduced that input to Koukoulopoulos' Corollary 13.4, so the Bombieri–Vinogradov theorem for `Λ` is now conditional on Corollary 13.4 (Möbius sums in progressions), which is not proved; the small-conductor input is reduced, not discharged (`docs/sg_character_large_sieve.md` §22, `lean/PsiQ2/SophieGermain/LowerBound/SmallConductor.lean`). Brief 67 formalised the book's proof of Corollary 13.4, so the Bombieri–Vinogradov theorem for `Λ` is now conditional on the Siegel–Walfisz theorem and a mean-value theorem for multiplicative functions (Koukoulopoulos' Theorem 13.2), neither proved here (`docs/sg_character_large_sieve.md` §23, `lean/PsiQ2/SophieGermain/LowerBound/MoebiusProgressions.lean`).

See `docs/sophie_germain_notebook.md` for the proved proof chain.
`docs/INDEX.md` classifies the documentation tree into living documents,
frozen records, and brief artifacts.

### The group-theory track: gt-briefs 01–21

On 2026-12-23 this repository forked from `mapematics` at master `c6721a0`,
freezing the sieve track here at Brief 80 and taking over all group-theory
work (the fossilization contract is in `AGENTS.md`). The mission had two
halves: close the honesty gap of the paper's Corollary 2 — its two
cited-but-unformalised inputs — and bring the paper's proof sketches to
specialist standard. Both are complete, and gt-briefs 14 and 15 then removed
the arithmetic input from the sharp theorem. What remains open is which
family attains the maximum in general, and the paper says so.

- **gt-brief-01** (extraction, nothing proved): fork verification, the
  fossilization contract, and the line-by-line extraction of the two
  unformalised dependencies of Corollary 2 into `docs/gt_dependencies.md`.
- **gt-brief-02** machine-checked Herzog–Longobardi–Maj's second-maximal
  inequality at odd `q` (`thm9StatementOdd_proved`), the input the proof of
  Theorem A consumes at its opening step.
- **gt-brief-03** machine-checked Theorem A part (1) at `q = 3`, both halves
  — the `85/301` bound with its equality classification
  (`hlmTheoremAQ3Statement_proved`). Every input Corollary 2 consumes was
  then machine-checked in exactly the form the proof consumes it.
- **gt-brief-04** assembled Corollary 2 itself
  (`hlmCorollary2Statement_proved`). The honesty gap was closed.
- **gt-brief-05** formalised outward: Theorem A part (2) at `q > 3`, the
  inequality half, and Corollary B's uniform numerals `85/301` at `q = 3`
  and `337/2101` at `q > 3`, plus the strong form of Bertrand's postulate
  the variable-`q` pivot requires. The equality classifications at `q > 3`
  were excluded as not self-contained.
- **gt-brief-06** (extraction, nothing proved): the exact-upper-bound paper
  arXiv:1610.03669 line by line into `docs/gt_711_extraction.md`.
- **gt-brief-07** machine-checked the `7/11` theorem: Theorem 3 (the strict
  `1/(q−1)` bound uniform in `q`), Theorem 1, Proposition 2 (attainment —
  no equality classification exists in the source), and the unscoped
  inequality for all finite groups (`thm9Statement_proved`).
- **gt-brief-08** (docs-only): the gt-brief-07 review fixes.
- **gt-brief-09** brought the paper to specialist standard: every proof
  audited step by step against the Lean development and the cited sources
  (`docs/gt_paper_audit.md`), the proof sketches expanded, and Lemma 6′
  corrected with its missing "P cyclic" hypothesis. No Lean file touched.
- **gt-brief-10** (extraction, nothing proved): Proposition 7 of
  Herzog–Longobardi–Maj and the equality classifications at `q > 3` — what
  they consume, what they cost (`3200–5200` lines), and the recommendation
  to defer: nothing in the paper consumes them. The `2m` structure theorem
  citation was verified against the opened source in passing.
- **gt-brief-11** (verification and scoping, nothing proved): the
  second-family witness observation — `c(q) > τ(q)` follows when some prime
  `p ≤ q²/2` has a prime factor `ℓ > q` of `p − 1` — verified algebraically
  and sharpened (the constant `2` for `q ≥ 13`), the large-prime-factor
  literature extracted at the opened sources, and witnesses certified in
  exact arithmetic for every prime `13 ≤ q ≤ 10^8`
  (`docs/gt_tau_witness.md`, `scripts/gt_tau_witness.py`). Consequence:
  the paper's "remaining obstacle" is a finite intermediate range of
  arithmetic, not the least prime in an arithmetic progression.
- **gt-brief-12** machine-checked the witness interface: Proposition 9′ of
  the paper's draft at that time as
  `tau_lt_configMax_of_secondFamilyWitness`, the frontier
  `generalQ_sharp_of_largeFactorWitness`, and the explicitly conditional
  wrapper on the named unproved input `SecondFamilyWitnessesFrom` — the
  uniform existence of witnesses, which follows in the literature from
  cited large-prime-factor theorems and is not proved here.
- **gt-brief-13** (investigation and scoping, nothing proved): the
  sharpness of Lemma 6′, round one (`docs/gt_lemma6_sharpness.md`). The
  machine-checked equality chain was extracted step by step; exact
  generator counting and the large-centre/low-order joint inconsistency
  give an ordinary-mathematics candidate improvement of the ceiling from
  `τ(q)` to `τ₁(q)` (a `1/(2q³)`-scale improvement, not a uniform constant
  factor; not machine-checked). The exact arithmetic was upgraded: the
  drop optimisation made finite and exact over all 1104 small `(q, r)`
  pairs, the vacuity count corrected exactly (`572` of `1104`), the
  abelian action constraint computed — exactly one valid `τ`-regime index
  in the range survives it. The first exact extremal group in the
  Lemma-6′ shape was constructed at `(5, 31)`: `(C5)³ ⋊ C31` of order
  `3875` with `ψ′ = 116871/12122551`, attaining its pair-specific
  realisable arithmetic comparison to within a factor `0.904`. The
  recommendation, accepted on review: no immediate Lean proof brief; a
  bounded ordinary-mathematics scoping round on the nonabelian action
  obstruction, with the `τ₁` formalisation as a legitimate fallback.
- **gt-brief-14** machine-checked the sharp theorem for every odd prime `q`
  with `q² ∣ |G|` and no numerical hypothesis (`generalQ_sharp`). When a
  cyclic Sylow subgroup for the largest prime is not normal, every prime
  dividing the relevant centraliser index divides it at least three times;
  this bounds that case by `tauCube q`, below `c(q)` for every odd prime
  `q`. `GeneralQConjecture q` is therefore proved
  (`generalQConjecture_holds`), and neither `(IC)` nor the witness condition
  is needed. The brief has no tag of its own; its commits are included in
  `gt-brief-15`.
- **gt-brief-15** extended the theorem from `q²` to `qᵏ` for every `k ≥ 1`
  (`generalQ_sharp_pow`, with `exists_powConfigMax` for the existence of the
  maximum), since the only lower bound the argument needs is `1/q²`. The
  case `k = 1` gives a second proof of the `85/301` criterion
  (`oddNilpotencyCriterion_of_pow`) that imports none of the `HLM*` modules.
  Which family attains the maximum for `k ≠ 2` was out of scope.
- **gt-brief-16** proved that a group of odd order with smallest prime divisor
  `q` and `ψ′(G) ≥ 1/q²` is supersolvable
  (`isSupersolvable_of_inv_sq_le_psiRatio`), and described its structure
  (`structure_of_inv_sq_le_psiRatio`). The constant `1/q²` is not the exact
  threshold. For `q = 3` the published bound `271/3647` of Baniasad Azad and
  Khosravi (arXiv:1905.00815) is stronger. mathlib has no definition of
  supersolvable groups at the pinned commit, so `General/Supersolvable.lean`
  gives one.
- **gt-brief-17** found the exact constant that gt-brief-16 left open. Among
  solvable groups of odd order with smallest prime divisor `q` that are not
  supersolvable, the largest `ψ′` is the largest `ψ′(C_p^e ⋊ C_ℓ)` over primes
  `p ≠ ℓ`, both at least `q`, where `e ≥ 2` is the order of `p` modulo `ℓ`. It
  is attained exactly by those groups times a cyclic group of coprime order
  (`supersolvable_threshold`). The bound `271/3647` for `q = 3` is due to
  Baniasad Azad and Khosravi (arXiv:1905.00815). The proof uses an
  order-increasing bijection to the cyclic group, published for all finite
  groups by M. Amiri (J. Pure Appl. Algebra 228, 2024) and proved here for
  solvable groups (`exists_equiv_orderOf_dvd`). Which pair `(p, ℓ)` attains
  the maximum in general was out of scope.
- **gt-brief-18** made the gt-brief-17 threshold explicit when `2q − 1` is
  prime: the pair `(2q − 1, q)` is the only one that attains it
  (`thresholdVal_lt_of_ne_two_mul_sub_one`, `isThresholdMax_two_mul_sub_one`).
  It is a short corollary. It says nothing about other `q`, or about how many
  such `q` there are.
- **gt-brief-19** proved the statement on Fitting length conditionally on a list of five groups found by computer (`Classification`), and then gave a paper proof that does not use the list (`docs/gt_fitting_length_two.md`). It has no tag of its own.
- **gt-brief-20** formalised that proof, so the theorems have no named hypothesis. The gt-brief-19 theorems are unchanged and stay conditional.
- **gt-brief-21** added a size bound for finite connected quandles, conditional on two published theorems and two GAP checks. It is not part of the paper on sums of element orders.

## Licences and credits

- **This project's code and data**: MIT — see `LICENSE`.
- **Exception**: `lean/PsiQ2/SophieGermain/SelbergOptimal.lean` is
  Apache-2.0 rather than MIT; see `THIRD_PARTY_NOTICES.md` and
  `LICENSES/Apache-2.0.txt`.
- **Thomas W. Judson's _Abstract Algebra: Theory and Applications_** is
  vendored in `sources/aata/` under the **GNU Free Documentation License
  (GFDL)** — see `sources/aata/COPYING`; source:
  <https://abstract.ups.edu/>. The GFDL applies to those files.
- **Dana C. Ernst's _An Inquiry-Based Approach to Abstract Algebra_** is
  vendored as chapter excerpts in `data/ernst/` under **CC BY-SA 4.0**
  (<https://creativecommons.org/licenses/by-sa/4.0/>); source:
  <https://github.com/dcernst/IBL-AbstractAlgebra>. That licence applies to
  those files.
- **mathlib** (leanprover-community) is **Apache 2.0** and is **not** vendored
  here — the extraction pipeline reads a pinned checkout managed by elan/lake
  (see `lean/`); only derived data (nodes/edges/analyses) is in this repo.

## Data

Large regenerable pipeline outputs — mathlib/ring/field extraction graphs,
order-theory outputs, invariant tables, and related artifacts — are not all in
git. They are mirrored in the private HF dataset
`cybercatcatcher/mapematics-data`; see `data/MANIFEST.md` for paths, sizes,
sha256 checksums, dataset revision, and brief-specific additions. Everything
else regenerates from the extraction and analysis scripts.

## Setup

- Python 3.14+; install pinned deps: `pip install -r requirements.txt`
  (or use the repo venv in `.venv/`).
- Lean: install elan, then `elan default leanprover/lean4:v4.36.0`.
  A portable elan may live in `.tools/elan-home` on machines used for this
  repository.
- mathlib cache:

```bash
  cd lean
  lake exe cache get
  ```

  This downloads prebuilt mathlib oleans for the pinned commit; do **not**
  build mathlib from source.
- Optional LLM backend for the legacy extraction pipeline: put
  `ANTHROPIC_API_KEY=...` in `.env` (gitignored) and set the model with
  `--model` or `MATHATLAS_ANTHROPIC_MODEL`. Never commit `.env`.

## Building and checking the formalisation

```bash
cd lean
lake build
bash PsiQ2/check.sh
```

`check.sh` is the authoritative integrity gate: forbidden-artifact scan,
complete library build, statement-fingerprint comparison, and axiom audit.
Use `python3` on the current PATH; on Windows run the shell script from Git
Bash or an equivalent POSIX shell.

## Running the legacy atlas pipelines

mathlib ground-truth graph:

```bash
cd lean && lake env lean MathAtlas/ListEnvironment.lean   # environment name index
cd lean && lake env lean MathAtlas/Extract.lean           # raw declaration dump
python -m extract.mathlib.postprocess                     # nodes/edges jsonl + stats
```

Judson textbook graph:

```bash
python -m sources.fetch_judson                  # fetch pinned PreTeXt source (already vendored in sources/aata)
python -m extract.judson.parse_pretext          # layer 1: structural parse, xref edges
python -m extract.judson.write_agent_cache      # compile authored answers into the response cache
python -m extract.judson.run_layer2 --backend agent --input-variant with_xrefs --write-final
python -m extract.judson.run_layer2 --backend agent --input-variant without_xrefs
python -m extract.judson.selfcheck              # xref-recall metrics -> data/judson/selfcheck.json
```

Concept layer, alignment, and scoring:

```bash
python -m extract.concepts.build_judson_concepts   # judson concepts + merges
python -m extract.concepts.build_edges_v2          # edges.v2.jsonl + change log
python -m extract.alignment.assemble               # alignment.jsonl from cache
python -m extract.concepts.build_concepts          # assembled concepts.jsonl
python -m extract.scoring.score                    # data/scores/
python -m extract.scoring.export_concepts          # viewer/data/concepts.json
```

Brief 3 v3 alignment pipeline (does not overwrite Brief-2 outputs):

```bash
python -m extract.alignment.docstrings             # scrape mathlib docstrings
python -m extract.alignment.retrieve_v3            # lexical_v2 + embedding retrieval
python -m extract.alignment.gen_checks             # lean/alignment_checks/*.lean
python -m extract.alignment.lean_checks            # compile checks, capture exact?
python -m extract.alignment.merge_lean             # canonical lean_checks.jsonl
python -m extract.alignment.assemble_v3            # alignment v3 from base+overlay+lean
python -m extract.alignment.gen_none_evidence      # none_evidence.jsonl
python -m extract.concepts.build_concepts --alignment data/alignment/v3/alignment.jsonl --out data/concepts/v3/concepts.jsonl
python -m extract.scoring.score --concepts data/concepts/v3/concepts.jsonl --alignment data/alignment/v3/alignment.jsonl --out data/scores/v3/all --classifications extract/scoring/disagreement_classification_v3.yaml
python scripts/build_review_sample_v3.py           # LAST, after alignment frozen
```

Viewer export and serving:

```bash
python -m extract.viewer_export     # writes viewer/data/{mathlib,judson}.json
cd viewer && python serve.py 8766   # then open http://127.0.0.1:8766/index.html
```

Use `viewer/serve.py` rather than `python -m http.server`: the stdlib server
speaks HTTP/1.0, which Chromium's fetch intermittently aborts mid-stream on
Windows.

Tests:

```bash
python -m pytest tests/ -q
```

Some numerical scripts for the later Sophie Germain work are Rust single-file
programs under `scripts/`; their usage is documented in file headers and the
relevant brief/specification.

## Layout

```
lean/          Lake project, original MathAtlas extractor, and PsiQ2 formalisation
sources/       pinned Judson PreTeXt source and mathlib yaml copies
extract/       mathlib postprocessing, textbook parsers, alignment/scoring, viewer export
schema/        pydantic models + graph validation
data/          generated graphs, certificates, scans, and analysis outputs
cache/         deterministic LLM response cache (agent backend, committed)
conjecture/    finite-group conjecture generation, GAP runners, stress-test machinery
viewer/        static Cytoscape viewer and atlas export
tests/         schema, parser, infrastructure, regression, and output-validation tests
docs/          schema, decisions, findings, corrections, notebooks, and readiness notes
specs/         brief specifications, one per brief
paper/         current paper drafts and export tooling (updated at each brief
             review — see AGENTS.md for the versioning convention)
review/        independent scoring and review artifacts
scripts/       survey, certificate, numerical-scan, review-sample, and upload scripts
```
