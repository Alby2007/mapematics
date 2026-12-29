# Math Atlas

Math Atlas began as a concept-dependency-graph project: a Lean/mathlib
ground-truth graph and textbook extraction graphs sharing one schema, aligned
and scored against each other. It has since developed into a broader
computational mathematics repository whose current centre of gravity is the
machine-checked `lean/PsiQ2` development:

1. sharp bounds for sums of element orders in non-nilpotent groups of odd
   order; and
2. a completely explicit, formalised Selberg-sieve upper-bound package for
   Sophie Germain primes.

The original atlas pipeline, data products, viewer, and negative/positive
experimental results remain in the repository and are summarised below.

## Current status

The latest frozen brief is **Brief 116**: it adds, with no premises, `chenCount1394_lower` (factor size `X^{13/94}` at Theorem 41's constant `K`, a larger exponent at the same constant) and `chenCount748_lower` (factor size `X^{7/48}` at the **smaller** constant `(21/100)·K`, so a trade of constant for exponent), by new files only with finer grids and the cover threshold `1 + 10⁻⁵`; thresholds are ineffective, Theorem 41 and every frozen file are unchanged, and the `3/11` count stays conditional on the open `H₂` (notes §71). Its local tag is `brief-116`. Before it, **Brief 113**: it adds `wellFactorableWeights_obligation` (`H₂`, the hypothesis restated for well-factorable weights: the bound on the single sum `Σ_d λ(d) r(d)` for weights that factor at every split of a window, as in Bombieri–Friedlander–Iwaniec's definition), proves `H₁ ⇒ H₂` and `H₂` at every level `θ ≤ 1/2`, shows the sieve's own pieces are well factorable weights, and re-derives the `3/11` count from `H₂` as `chenCount311_lower_of_wf` (**conditional on `wellFactorableWeights_obligation (29/50)`, which is open, not proved here, and not covered by any published theorem: the fixed-class level is `4/7 < 29/50`**; notes §68). Its local tag is `brief-113`. **Brief 114** is records only (no Lean declaration, fingerprint or baseline entry changed; notes §69): a computation of what the `3/11` argument needs at lower-sieve level `4/7`. In the model, with the exact switched density the margin at `(3/11, 4/7)` is positive (`⩾ 0.000229`, rigorous by interval computation), and a grid of resolution `1/6400` with cover threshold `1 + 10⁻⁵` also gives a positive margin (`⩾ 0.0000934`); the library's formal grid does not, and the full budget needs level `⩾ 0.5746` even for the exact density. No change of weighting helps, and nothing here proves `H₂`, which stays open at `29/50` and at `4/7`. **Brief 115** is records only (no Lean declaration, fingerprint or baseline entry changed; notes §70): a computation, in the model of §59.1, of how far the unconditional exponent could be pushed at level `1/2` by trading the count's constant for exponent. Theorem 41 (`13/96`) is unchanged; with the exact densities the frontier lies between `0.1416` (the full constant) and `0.1513` (a positive constant), and formal grids reach, for example, `1/7` at `0.2575` times the constant with Theorem 41's grid size, each at a smaller constant and each only an estimate of a formalisation that has not been started. Before it, **Brief 112**: it records that the encoded `wellFactorableLevel_obligation` is false for every `θ` (`wellFactorableLevel_obligation_false`), adds the corrected `wellFactorableLevelBounded_obligation` (the old body with `ε < θ` added), re-derives the `3/11` count from it as `chenCount311_lower_of_bounded` (**conditional on the corrected hypothesis at `29/50`, which is open and not proved here**), proves the corrected hypothesis at every level `θ ≤ 1/2` (a satisfiability witness, not a result at `29/50`), and adds `docs/hypothesis_audit.md` (notes §67). Its local tag is `brief-112`. Before it, **Brief 110** (Brief 111 was records only), the count of primes `p ∈ (X, 2X]` with `Ω(2p + 1) ⩽ 2` and every prime factor of `2p + 1` at least `X^{3/11}`, machine-checked as `chenCount311_lower_of` **conditional on the open distribution hypothesis `wellFactorableLevel_obligation (29/50)`, which is not proved here and not known for the residue class of `2p + 1`** (the unconditional exponent is `13/96`); not evidence toward the Sophie Germain conjecture (notes §65). Its local tag is `brief-110`. **Brief 111** (records only; no Lean declaration was added or changed) froze that work and opened the research programme on `H`: it records that `H` as encoded is refutable (the quantifier on `ε` is unrestricted) with a candidate correction not adopted, that no opened fixed-class theorem gives the single-split bilinear form at the level `0.5795`, and that the class `−2̄` question is not settled; Job 1 is frozen and the `X^{3/11}` count stays conditional on the open `H` (notes §66). Before Brief 110, **Brief 109**, the mechanical generalisations of the Chen assembly: the
switched sieve for every `α`, the diagonal `β = α`, and the count with the lower-sieve level as a
parameter, machine-checked and consistent with Briefs 100 and 102; its endpoint
`chenCount311_lower_of_margin` assumes the open `wellFactorableLevel_obligation` and an
unverified margin premise, and no count at `X^{3/11}` is claimed (notes §64). Its local tag is
`brief-109`. Before it, **Brief 108**, Iwaniec's boxed lower sieve applied to `2p + 1` with the
small primes removed and the remainders bounded by the open distribution hypothesis `H`
(`wellFactorableLevel_obligation`): `chenMainGenWF_lower` and `chenMain311WF_lower` are
machine-checked with `H` as an explicit premise, which is not proved, give a lower bound for a sifted
sum and not a count, and are not evidence toward the Sophie Germain conjecture (notes §63). Its
tag is `brief-108`. Before it, **Brief 107**, the main terms of Iwaniec's boxed Rosser weights compared with
Rosser's `F(s)` and `f(s)` with an explicit error, and the two sieve inequalities for `2p + 1` that
combine them with Brief 105's bilinear remainders; machine-checked and unconditional, with the
dimension hypothesis a premise, no remainder bounded and no count claimed (notes §62). Its local tag
is `brief-107`. Before it, **Brief 105**, the combinatorial part of Iwaniec's 1980 sieve, machine-checked
and unconditional: the boxed Rosser weights with their sandwich, Lemma 1, the count of signatures
`< exp(8ε⁻³)`, and the boxed remainder of `2p + 1` as a sum of bilinear forms with `IwaniecCoeff`
coefficients; no remainder is bounded and no count is claimed (notes §60). Its local tag is
`brief-105`. Before it, **Brief 104**, the design of the `3/11` route: Iwaniec's bilinear-remainder
sieve opened; at `α = 3/11` only the lower sieve needs a level above `½`, namely `289/500`; and the
hypothesis registered, open, as `wellFactorableLevel_obligation` (definitions only, notes §59). Its
local tag is `brief-104`. Before it, **Brief 103**, records only: no opened distribution theorem above
level `½` covers the class `−2̄ (mod q)` that `q ∣ 2p + 1` imposes; `3/11` does not survive grid
densities at levels `(4/7, 4/7, 1/2)`; and the route needs the Deshouillers–Iwaniec bounds,
beyond mathlib (notes §58). Its local tag is `brief-103`. Before it, **Brief 102**, the last two
steps at level `½`:
`chenCount1396_lower`, with no premises, gives for all large `X` at least `K·X/(log X)²`
primes `p ∈ (X, 2X]` with `Ω(2p + 1) ⩽ 2` and every prime factor of `2p + 1` at least
`X^{13/96}`, with the same `K = vConst·2e^γ/1600`; `chenCount8b_lower` gives the `X^{1/8}`
count with `(3/2)·K`. Both rest on an assembly for general exponents with the margin budget
as a parameter (notes §57). Its local tag is `brief-102`. Before it, Brief 101, records only: the exponent frontier of the current
weight past `X^{1/8}` (about `X^{0.135}` with the same constant, by interval computation, not
in Lean; no larger exponent is claimed), and the fidelity map at paper v54 (notes §56). Its
local tag is `brief-101`. Before it, **Brief 100**, factor size `X^{1/8}`, part four:
`chenCount8_lower`, with no premises, gives for all large `X` at least
`vConst·2e^γ/1600 · X/(log X)²` primes `p ∈ (X, 2X]` with `Ω(2p + 1) ⩽ 2` and every prime
factor of `2p + 1` at least `X^{1/8}`, the counted set written out in the statement and the
constant the same as `chenCount_lower`'s (notes §55). Its local tag is `brief-100`.
Brief 99 proved the switched side, and Brief 98 the sieve side, for general exponents. Brief 97 proved Chen's constant comparison at `1/8` (`chenMargin8_ge`). Brief 96, records only, tabulated the expositions
of Chen's theorem and tested what gives `3/11`. Brief 95 was the
factor-size exponent, part two. `chenCountExp2_lower` (no premises) takes the subtraction route to its limit,
`X^{103/1000}`. Notes §50 record where `3/11` is attributed, with no derivation found in
any opened source, and map what a `3/11` weighting would need.
Brief 94 traced why the size condition is `X^{1/10}`, showed by interval computation that
this weighting cannot reach `3/11`, and proved `chenCountExp_lower` at `X^{51/500}`. Brief 93 is the quantitative Chen endpoint: `chenCount_lower`
(no premises) gives, for all large `X`, at least `K·X/(log X)²` primes `p ∈ (X, 2X]` with
`Ω(2p + 1) ⩽ 2` and prime factors `⩾ X^{1/10}` (explicit `K = vConst·2e^γ/1600`, tiny;
ineffective `X₀`; `X^{1/10}` rather than the source's `t^{3/11}`). Brief 92 is source verification and the release candidate:
the endpoint cited to Friedlander–Iwaniec, *Opera de Cribro* Theorem 25.11, as reproduced by
Garcia–Luca–Shi–Udell (2020, Theorem 6), with the multiplicity proviso of
`docs/fidelity_audit.md` §3.1.1; the fidelity catalogue brought to paper v48; and the record
`docs/RELEASE_CANDIDATE.md`, with no change to what is proved.
Brief 91 is the statement-fidelity audit
(`docs/fidelity_audit.md`): every numbered paper item checked, Lean against paper and
paper against the published source. Brief 90 closes the proof of Siegel–Walfisz (below). Brief 89, the sixth step: Siegel's theorem (Koukoulopoulos' Theorems 12.9 and 12.10,
by Goldfeld's argument), with an ineffective constant, is machine-checked
and unconditional, together with the Siegel–Walfisz theorem for `ψ`. The linear
sieve is proved in the library (`linearSieve_proved`, Briefs 77–82). Its local
tag is `brief-89`; tags are
pushed after independent review.

Brief 90 completes the proof of Siegel–Walfisz (blueprint:
[`docs/siegel_walfisz_plan.md`](docs/siegel_walfisz_plan.md)): from `ψ` to `π`, the
registered `siegelWalfisz_obligation` is proved (`siegelWalfisz_proved`), and with it the
endpoint for `2p + 1` holds with no premises: `exists_prime_almostPrime_two_mul_add_one`,
for every `P₀` there is a prime `p > P₀` such that `2p + 1` has at most two prime factors
counted with multiplicity. This is a Chen-type theorem for the linear form `2p + 1`, a
formalisation of known mathematics, not a new result. It rests on Siegel's theorem, so its
implicit constants are ineffective, and it is an existence statement that gives no explicit
`p`. It does not prove that infinitely many Sophie Germain primes exist: the Sophie Germain
conjecture remains open, and the parity barrier is untouched. The one-page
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
- **Unconditional, the linear sieve.** The linear sieve (GSM 203 p. 202,
  Iwaniec's beta sieve at `κ = 1`), registered as `linearSieve_obligation`, is
  proved in the library (`linearSieve_proved`, Briefs 77–82). It is a known
  theorem, formalised.
- **Unconditional since Brief 90, Siegel–Walfisz and the `P₂` endpoint.** The
  Siegel–Walfisz theorem in the registered `π(x; q, a)` form (`siegelWalfisz_proved`,
  ineffective), and the Chen-type theorem for `2p + 1`
  (`exists_prime_almostPrime_two_mul_add_one`, no premises). The endpoint is a known
  theorem: the case (a, b, c) = (2, 1, 1) of Friedlander–Iwaniec's linear-form Chen
  theorem [*Opera de Cribro*, Theorem 25.11], as reproduced by Garcia–Luca–Shi–Udell
  (2020, Theorem 6), provided its "at most two prime factors" counts with multiplicity
  (the primary source has not been opened; see `docs/fidelity_audit.md` §3.1.1).
  Since Brief 93 the formalisation also proves a count (`chenCount_lower`, no premises):
  for all large `X`, at least `K·X/(log X)²` primes `p ∈ (X, 2X]` have `Ω(2p + 1) ⩽ 2`,
  with every prime factor of `2p + 1` at least `X^{1/10}`, where
  `K = vConst·2e^γ/1600 ≈ 3.6 × 10⁻⁸`. The constant is explicit (and tiny); the
  threshold `X₀` is ineffective, through Siegel–Walfisz. A cumulative form for `p ⩽ X`
  follows. The size condition is `X^{1/10}` rather than the source's `t^{3/11}`, and
  none of this is about Sophie Germain primes. Brief 94 raises the size condition to
  `X^{51/500}` (`chenCountExp_lower`, no premises, `K = vConst·2e^γ/3200`), and shows
  that this weighting cannot reach `3/11`. The margin turns negative between `α = 3/20`
  and `4/25`, by interval computation, not Lean (notes §49). Brief 95 takes the
  subtraction route to its limit, `X^{103/1000}` (`chenCountExp2_lower`, no premises,
  `K = vConst·2e^γ/80000`), and maps what the literature's `3/11` would need (notes §50).
  Brief 96 records, by interval computation, that `3/11` needs sieve level near
  `x^{4/7}`, and a class form unclear for `2p + 1` (notes §51).
  Brief 97 proves Chen's constant comparison at sifting level `x^{1/8}` (`chenMargin8_ge`);
  this is a margin, not yet a count (notes §52).
  Brief 98 proves the sieve side of Chen's chain (`S₁`, `S₂`) for general exponents, at
  `x^{1/8}` included; the switched sums remain, so this is not a count (notes §53).
  Brief 99 proves the switched side for general exponents, with the density grids at
  `x^{1/8}` certified in Lean; the assembly remains, so this is not a count (notes §54).
  Brief 100 assembles the chain into the count `chenCount8_lower` (no premises): factor size
  `X^{1/8}`, written out in the statement, and the same constant as `chenCount_lower` (notes §55).
  Brief 101, records only, maps how far past `X^{1/8}` the current weight could go (about
  `X^{0.135}` with the same constant, by interval computation, not in Lean), and claims no
  larger exponent (notes §56).
  Brief 102 proves the counts `chenCount1396_lower` (factor size `X^{13/96}`, the same
  constant) and `chenCount8b_lower` (`X^{1/8}`, constant `(3/2)·K`), with no premises (notes §57).
  Brief 103, records only, finds no opened distribution theorem above level `½` for the class
  that `2p + 1` imposes, so `3/11` stays out of reach (notes §58).
  Brief 104 designs the `3/11` route and registers its hypothesis, open and assumed by no theorem
  (notes §59).
  Brief 105 formalises Iwaniec's boxed Rosser weights and his Lemma 1, writing the boxed
  remainder of `2p + 1` as a sum of bilinear forms of the registered shape; unconditional, it
  bounds no remainder and claims no count (notes §60).
- **Conditional, as recorded.** The Bombieri–Vinogradov theorem for `Λ` is machine-checked
  conditional on the Siegel–Walfisz theorem alone, which Brief 90 proves; the theorem keeps
  that premise in the library, and its constants are ineffective. Conditional on
  Siegel–Walfisz, infinitely many primes `p` have `Ω(2p + 1) ⩽ 7`: a known result, far
  weaker than Chen's theorem. Chen's constant comparison is
  machine-checked as `M(1/1000) ⩾ 1/100`; it is unconditional, and by itself
  it does not prove the weighted sum positive. The linear sieve, registered as a single named
  obligation faithful to GSM 203 p. 202, is now proved in the library
  (`linearSieve_proved`). Chen's argument for `2p + 1` is machine-checked
  conditional on the Siegel–Walfisz theorem alone (Brief 82), and Brief 90
  discharges that premise; the result is known, and this is a formalisation, not a
  new theorem.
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
- **General-`q` framework.** The sharp bound and equality classification are
  proved from the explicit numerical inequality `τ(q) < c(q)`, where `c(q)` is
  the maximum over two explicit semidirect-product families. The group theory
  is therefore complete once that arithmetic input is available.
- **Arithmetic input.** The sufficient index condition `(IC)` asks that the
  least prime `p ≡ 1 (mod q)` satisfy `p ≤ (q−1)^2`. It is certified in Lean
  through `q ≤ 10^4`; external computation extends the check through
  `q ≤ 10^8`. Whether it holds for every prime `q ≥ 5` is open.
- The same development formalises the needed Amiri–Jafarian Amiri–Isaacs input,
  HLM Lemma 2.4, and the relevant structure theorem for groups with a cyclic
  subgroup of prime index, rather than treating them as black-box assumptions.

Paper draft: `paper/Sharp bound sums of element orders odd order.md`.
The module map is in `lean/PsiQ2/ARCHITECTURE.md`.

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

## Machine-checked results: finite convex geometries

In a finite convex geometry with no free set of more than `h` points, every set of `2h` points has a Radon partition, so the Radon number is at most twice the Helly number; for `h ≥ 2` examples attain it (`lean/ConvexGeometry/Radon.lean`, checked by `lean/ConvexGeometry/check.sh`). The identification of `h` with the Helly number is Jamison-Waldner's theorem and is not in Lean. The bound was already known for Carathéodory number at most 2. A short draft note is `paper/radon-helly-note.docx`. Internal review only; no specialist review, and no MathSciNet or zbMATH search.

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
- the project's first explicit `x/(log x)^2` upper bounds and reciprocal convergence;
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

### Building on a small machine

Memory and the low-memory script (Brief 117). Since Brief 116 two modules,
`SwitchedGrid1394` and `SwitchedGrid748`, are large: each needs a peak working set of about
6 GB when compiled alone (6.1 and 6.0 GB measured, of which about 3.2 GB is the mapped mathlib
`.olean` files that every module in the library loads; the median over the other modules built in
one clean run was 3.2 GB, and the next heaviest were `SwitchedGrid8b` at 4.4 GB, `SwitchedGrid1396`
at 4.2 GB and `GeneralQ/ICCertificates` at 4.1 GB). Plain `lake build` starts several modules at
once, so on a machine with about 8 GB it can run out of memory and be killed (the reviewer's 8 GB,
2-core machine, exit 137). At the pinned version (Lake 5.0.0, Lean v4.36.0) `lake build` has no
option that limits how many modules it builds at once (`lake build --help` lists none; the build
command takes targets, `-o` and `--package` only), so `tools/build_lowmem.sh` builds the two heavy
modules one at a time and then runs an ordinary `lake build` for everything else:

```bash
cd lean && lake exe cache get && cd ..   # once, in a fresh clone: mathlib's prebuilt cache (see Setup)
bash tools/build_lowmem.sh               # from the repository root, in Git Bash or a Linux shell
cd lean && bash PsiQ2/check.sh           # then the gate; its own `lake build` finds everything built
```

A fresh clone also needs `lean/.lake` to be built from nothing: the first `lake exe cache get`
fetches mathlib's source revision with git before it unpacks the prebuilt files (about 5 minutes
here, with the archive already in the local cache), and the project's own modules then take about 37
minutes with `tools/build_lowmem.sh` (Brief 118, a genuinely clean clone). The gate takes about
8.5 minutes after that. The finished `lean/.lake` is about 9.3 GB, of which about 2.2 GB is the
project's own build products and 7.1 GB mathlib and the other packages.

The script writes only to `lean/.lake` (like `lake build`), stops at the first failure and does not
touch mathlib's cache. Timings on the author's machine (AMD Ryzen 5 7600, 6 cores / 12 threads,
31 GB, Windows 11; unconstrained, so these are not small-machine figures): `SwitchedGrid1394`
alone 149 s, `SwitchedGrid748` alone 142 s, and the remaining project modules 1,006 s with all 12
threads; a full build of the project's own modules from an empty project build directory took about
40 minutes in all. A machine with fewer cores will take longer in the last step. The memory figures
are Windows peak working set sampled every 0.3 s; on Linux the resident-set peak will be
comparable but not identical.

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
