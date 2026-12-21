# Brun's lower sieve for the Sophie Germain congruence sieve — Brief 45 working document

This document is the technical record of Brief 45: the literature verification, the
cross-system audit, the reuse audit, and the design decisions for the project's first
positive lower-bound theorem. Sections 1–3 are Workstream 1; the reuse audit
(Workstream 2) and design notes (later workstreams) are appended as the brief proceeds.

## 1. Sources consulted, and how

Load-bearing (opened and read at the relevant theorems):

- **Koukoulopoulos, *The Distribution of Prime Numbers* (GSM 203, AMS, 2019)** —
  author's preliminary version distributed with the publisher's permission
  (`dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf`), downloaded and read
  in full at Chapter 17 (*Twin primes*, pp. 174–179), which contains the complete
  development of Brun's pure sieve in a dimension-2 instance: equations (17.1)–(17.12)
  and Theorem 17.1. This is the brief's primary anchor: a peer-reviewed AMS monograph,
  read directly.
- **Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed.
  (GSM 163, AMS, 2015)**, Chapter I.4 (*Sieve methods*), §I.4.2: Theorem 4.1 (Brun) and
  Corollary 4.2 — the pure-truncation theorem and its pointwise consequence. Accessed
  through the AMS free preview text (`ams.org/bookstore/pspdf/gsm-163-prev.pdf`); the
  preview could not be downloaded programmatically (403), but its full text of the
  relevant theorem and proof was captured verbatim and read. Theorem 4.1 states: with
  `χ_t` the characteristic function of `{n : ω(n) ≤ t}`, the functions
  `μ_i(n) := μ(n)χ_{2h+2−i}(n)` (i = 1, 2) satisfy `μ₁ ∗ 1 ≤ E ≤ μ₂ ∗ 1`, where `E` is
  the coprime-point mass; the proof evaluates the truncated sum as
  `Σ_{r≤t} (−1)ʳ C(k,r) = (−1)ᵗ C(k−1,t)` for `ω(n) = k`, "easily obtained by
  induction on t". (The same statement, numbered Theorem 12.1, appears in the author's
  earlier-edition preview `gsm-134-prev.pdf`, likewise captured.)
- **Cojocaru–Murty, *An Introduction to Sieve Methods and their Applications* (LMS
  Student Texts 66, Cambridge, 2005)**, Chapter 6 §6.1 *Brun's pure sieve* (pp. 81–87).
  The chapter is paywalled; its existence, numbering (Theorem 6.1.2 is the pure-sieve
  estimate) and structure are confirmed from the publisher's pages, and its hypotheses
  (`|R_d| ≤ w(d)`, `w(p) < C`, `Σ_{p≤z} w(p)/p < D log log z + E`) are as quoted in
  secondary summaries. Because the chapter itself could not be read, **nothing in this
  brief rests on it**; it is recorded because it is the standard classroom reference.

Orientation only (not cited as weight-carrying): Evertse's Leiden lecture notes
chapter 8; Kedlaya's MIT notes §12.2. Both conform to the same structure.

## 2. Brun's pure sieve — the verified statements

All equation numbers in this section are Koukoulopoulos Chapter 17 unless otherwise
stated.

### 2.1 The truncation inequalities (the combinatorial core)

The sieve of Eratosthenes–Legendre writes the sifted count exactly as
`S = Σ_{d|P(z)} μ(d) |A_d|` (his (17.2)), which is useless because the full sum has too
many terms. Brun's pure sieve truncates by the number of prime factors. The pointwise
fact, confirmed identically in both monographs read:

> For squarefree `m` with `ω(m) = k` prime factors and truncation level `t ≥ 0`:
> `Σ_{d|m, ω(d)≤t} μ(d) = Σ_{r=0}^{min(t,k)} (−1)ʳ C(k,r) = (−1)ᵗ C(k−1,t)` when
> `k ≥ 1`; and the sum is `1` when `k = 0` (i.e. `m = 1` coprime), for every `t`.

Hence, pointwise in the sifted element (Tenenbaum Thm. 4.1, Koukoulopoulos (17.5)/(17.6)):

- at **odd** truncation `t = 2ℓ−1`: the truncated sum is `1` if the element survives,
  `0` if `1 ≤ k ≤ t`, and `−C(k−1,t) ≤ 0` if `k > t` — always `≤` the survivor
  indicator. **Lower bound.**
- at **even** truncation `t = 2ℓ`: the same with sign `+C(k−1,t) ≥ 0` — always `≥` the
  survivor indicator. **Upper bound.**

Sanity checks against trivial cases, as required: `t = 1` (odd) gives
`S ≥ |A| − Σ_p |A_p|` ✓; `t = 0` (even) gives `S ≤ |A|` ✓. The reviewer-supplied
per-element formula `(−1)ʳC(j−1,r)` for the `j > r` case is confirmed exactly as
written, and the literature in fact gives the uniform closed form `(−1)ᵗC(k−1,t)` for
all `k ≥ 1` — the `1 ≤ k ≤ t` cases are the vanishing of `C(k−1,t)` when `t > k−1`.
This uniform form is what the Lean proof should target: one identity, no case split on
the `k ≤ t` / `k > t` boundary.

### 2.2 The dimension-2 instance, as the literature presents it

Koukoulopoulos develops the entire machine for the twin-prime sieve: the sequence
`n(n+2)` for `n ≤ x`, sifted over primes `p ≤ y`. Its structure is **identical** to the
Sophie Germain sieve on `n(2n+1)`:

- the local density: `ρ(2) = 1` bad residue class at the prime 2 (for twins: `n` even;
  for SG: `n` even — since `2n+1` is always odd, exactly as for `n+2`), and exactly
  `ρ(p) = 2` bad classes at each odd prime (twins: `n ≡ 0, −2`; SG: `n ≡ 0, −1/2`);
- multiplicativity of the root count via CRT;
- the distribution law `N(x; d) = x·ρ(d)/d + O(ρ(d))` for squarefree `d` (his (17.3)),
  elementary because integers are exactly equidistributed in residue classes.

**Transfer assessment: there is nothing to transfer.** Every step of the argument is
in terms of `ρ` alone; the twin and SG instances have the same `ρ`. The single point to
check during implementation is that no step uses a property of the shift `+2` beyond
the density (it does not — the density facts are the entire input, his (17.3) and the
line following it). The dimension-2 instance is therefore not a reconstruction but a
direct instance of the published argument with a renamed sequence. This is the
strongest possible answer to the spec's transfer question.

### 2.3 The analysis: main term, tail, remainder, numerology

With truncation `2ℓ` (even, for the upper side; the lower side is `2ℓ−1` and the same
estimates serve), writing `V(y) = ∏_{p≤y} (1 − ρ(p)/p)`:

1. **Main term.** `x·V(y)`, of size `x/(log y)²` in dimension 2 by Mertens' third
   estimate (his reference to Theorem 3.4(c)). For the lower-bound direction what
   matters is a **lower** bound on `V(y)` — see §4 for what is available to us.
2. **Tail** (his (17.11)): the truncation error in the main term is bounded by the
   *rearrangement trick* —
   `Σ_{d|P(y), ω(d)=2ℓ} ρ(d)/d ≤ (Σ_{p≤y} ρ(p)/p)^{2ℓ} / (2ℓ)!` —
   collecting the `2ℓ`-fold prime products in all `(2ℓ)!` orders. Then Stirling's
   elementary half `n! ≥ (n/e)ⁿ` gives `(e·λ/(2ℓ))^{2ℓ}` with `λ = Σ_{p≤y} 2/p`.
   Since `λ ≈ 2 log log y`, taking `ℓ` a large constant multiple of `log log y` makes
   the tail smaller than any fixed power of `log y` — in his concrete numerology,
   `≤ x/(log y)³` once `ℓ ≥ 3.99·Σ_{p≤y} 1/p`-scale.
   **No Rankin trick, no exponential moments: the factorial domination is the whole
   argument.** This is the form the Lean proof should implement — it is finite algebra
   plus one elementary factorial lower bound.
3. **Remainder.** Every truncated divisor `d | P(y)` with `ω(d) ≤ 2ℓ` satisfies
   `d ≤ y^{2ℓ}`, and the per-term errors `O(ρ(d))` sum crude-crudely to `≤ 4·y^{2ℓ}`
   scale; negligible against the main term once `(2y)^{2ℓ} ≤ x/(log x)³`-ish.
4. **Parameter assembly.** The two requirements — `ℓ` a large multiple of `log log y`
   (tail) and `2ℓ·log y` comfortably below `log x` (remainder) — meet at
   **`y = x^{1/(8 log log x)}`**, the classical sieve level. The conclusion, his
   (17.12): for `2 ≤ y ≤ x^{1/(8 log log x)}` and `x` large,

   `π₂(x, y) = x·(1 + O(1/log y))·(1/2)·∏_{3≤p≤y} (1 − 2/p)`.

   **This is a two-sided asymptotic for the survivor count** — the lower-bound
   direction read off it is exactly the tier-1 positive survivor count, at the cost of
   the `(log log x)²` loss against the truth-scale `x/(log x)²` (since
   `log y ≍ log x / log log x`). Confirmed: the pure sieve genuinely carries this loss;
   removing it is precisely what the linear sieve's `f(s)` lower bound buys at level
   `x^{1/2}`-scale — the tier-2 machine.
5. **What the monographs label Brun's theorem.** Theorem 17.1 in Koukoulopoulos:
   `π₂(x) ≪ x(log log x)²/(log x)²` and the convergence of twin-prime reciprocals —
   an *upper-bound* application of the same machine (since `π₂(x) ≤ π₂(x,y)`). The
   lower-bound direction of (17.12) is in the text as the engine but the named theorem
   is the upper bound. This brief's endpoint is the lower direction, so the Lean
   theorem cannot be called "Brun's theorem" without qualification — documentation
   will call it what it is: a positive survivor lower bound from Brun's pure sieve.

### 2.4 The binomial identity

`Σ_{r=0}^{min(t,k)} (−1)ʳ C(k,r) = (−1)ᵗ C(k−1, t)` for `k ≥ 1` — "easily obtained by
induction on `t`" in both monographs. It is finite algebra, to be proved in full in
Lean (Workstream 3); the literature role is confirmation, not input.

## 3. The cross-system audit (as of 2026-12-21)

Searched: mathlib at the pinned revision `fc4f59e5` (by direct tree inspection — the
full repository is vendored locally — plus compilation tests recorded in Workstream 2),
mathlib upstream, the Lean ecosystem, the Isabelle AFP, HOL Light, Coq, Mizar, metamath.

**Positive findings in the Lean ecosystem:**

- **The Rosser–Iwaniec linear sieve is formalized in full** in the LeanPool project
  (Jason Davies; `github.com/jasondavies/iwaniec-linear-sieve`, mirrored in
  `LeanPool/lean-pool`): Iwaniec's 1971 paper *On the error term in the linear sieve*
  in its entirety, including the Rosser sieve supports `D±`, the pointwise sieve
  property `Σ_{d∈D⁻, d|m} μ(d) ≤ [(m,P(z))=1] ≤ Σ_{d∈D⁺, d|m} μ(d)`, the sieve
  functions `f, F` by their delay-differential equations, and the Jacobsthal
  application. **This is a lower-bound sieve machine in a proof assistant** — strictly
  stronger technology than Brun's pure sieve. The project card states plainly that the
  definitions, statements and proofs were produced by AI agents under the author's
  supervision; the strong PNT and Mertens inputs are vendored from
  PrimeNumberTheoremAnd. The documentation site is machine-generated from the compiled
  code. Consequence for this brief: *the strongest form of the "first lower-bound
  sieve in any proof assistant" framing does not survive verification* — and the
  audit's job was exactly to catch this. What remains absent everywhere: Brun's *pure*
  sieve as a standalone elementary machine, and any positive survivor lower bound for
  any Sophie-Germain-like instance. A second consequence, for the tier-2 roadmap: the
  route document's centerpiece missing input — the linear sieve core — evidently now
  exists externally, which future briefs should weigh.
- Upper-bound sieve machinery is well-established in Lean: mathlib's
  `Mathlib.NumberTheory.SelbergSieve` (the upper framework this project builds on);
  `amellendijk/selberg-sieve4` and its continuation inside PrimeNumberTheoremAnd
  (Brun–Titchmarsh); `oddurs/lean-sieve` (twin-prime upper bound `O(N/log²N)` and the
  convergence of twin-prime reciprocals, proved and axiom-audited — all upper bounds).
- mathlib upstream has open PR #41394 (teorth) adding all three of Mertens' theorems
  with explicit error bounds, including the third theorem
  `∏_{p≤x}(1−1/p) ~ e^{−γ}/log x`. **Not merged, and not at the pinned revision** —
  unavailable to this project without a mathlib upgrade, which is out of scope.

**Negative findings:**

- mathlib at the pinned revision: no Brun anything (tree-wide search, zero hits), no
  Legendre sieve, no lower-bound sieve of any kind, no Mertens theorems.
  `NumberTheory/Chebyshev.lean` is definitions and trivialities only — no Chebyshev
  bounds. `SumPrimeReciprocals.lean` proves divergence of `Σ 1/p` only. The qualitative
  PNT and PNT-in-APs are present (as Brief 44 verified).
- Isabelle: the AFP and standard library contain only the *computational* sieve of
  Eratosthenes (prime enumeration as a list algorithm). No sieve-theoretic machinery
  of any kind found.
- HOL Light, Coq, Mizar, metamath: no sieve-theoretic lower-bound machinery found
  (searched by name and by concept; HOL Light and Isabelle have prime number theorem
  formalizations, but no sieve methods in the analytic sense surfaced anywhere).
- The Open Proof Network lists a kernel-checked Mertens second theorem (bounded-error
  form) — recorded for completeness; it is an AI-generated artifact outside every
  established library, and nothing in this brief uses it.

## 4. Consequences for the analytic input — the pivotal design fact

The one non-finite input the machine needs is a **lower bound on the Euler product**
`V(y) = (1/2)·∏_{3≤p≤y} (1 − 2/p)`, equivalently an **upper bound on the prime
reciprocal sum** with a controlled constant in the `log log` term, since
`log V(y) = Σ log(1−2/p) ≥ −Σ 2/p − O(1)`. What is available, costed:

- **(A) The project's own explicit bound — already machine-checked.**
  `primeReciprocalSum_le_eight_log_log_add_twenty` (MertensUpper.lean):
  `Σ_{p≤y} 1/p ≤ 8·log log y + 20` for `y ≥ 3`, built elementarily from the project's
  explicit `π(x) ≤ 8x/log x`. Zero additional cost. **Penalty: the exponent.** The
  constant `8` propagates to `V(y) ≥ c/(log y)^16`-scale (dimension 2 doubles it), so
  the endpoint rate becomes `x·(log log x)^{16}/(log x)^{16}`-scale instead of the
  literature's exponent 2. The tail analysis is *not* shape-damaged (only constants
  grow), because factorial domination beats any fixed `log log` multiple.
- **(B) Mertens' second theorem from the qualitative PNT by partial summation** —
  mathlib has `π(x) ~ x/log x` at the pin, and `NumberTheory/AbelSummation.lean`.
  Classical and rigorous; recovers the correct constant `1` asymptotically, hence
  exponent `2+o(1)`. Cost: a real analysis formalization exercise (partial summation
  for a prime-weighted sum, integral comparisons, `o(1)`-management) — days, not
  weeks, but not zero. Aesthetic cost: the endpoint then depends on the deep PNT for
  an input the classical theory obtains elementarily.
- **(C) The elementary classical path** (Chebyshev-type estimates ⇒ Mertens) — the
  faithful route, but mathlib at the pin has no Chebyshev bounds at all; this is the
  largest cost, a project in itself.

**Design decision: build the machine against (A).** The endpoint with exponent 16 is
already a valid tier-1 theorem — a positive, growing, unconditional survivor lower
bound — and the spec fixes in advance that the rate is whatever the machine delivers.
Option (B) is documented here as the upgrade path if the brief's schedule allows it as
a strictly stronger second theorem; it must never gate the endpoint.

## 5. The reuse audit (Workstream 2)

Component-by-component, verified against the sources and by compilation at the pinned
mathlib (`fc4f59e5`, toolchain v4.36.0). Statuses: **verbatim** = usable as-is;
**adapt** = thin wrapper or specialization needed; **missing** = must be proved in this
brief.

| # | Component | Status | Exact declarations / notes |
|---|-----------|--------|----------------------------|
| 1 | Dimension-2 local density | **verbatim** | `sgNu` (Sieve.lean): multiplicative, `sgNu p = ρ(p)/p` at primes (`sgNu_prime_eq_rootcount_div`), and `sgNu_eq_prod_rootcount_div_of_dvd_primorial` — exactly the literature's `w(d)/d` for `d ∣ P(z)`. Matches the Brun hypotheses with no conversion. |
| 2 | CRT root counts | **verbatim** | `natCard_sgZModRoots_eq_prod_rootCount_of_squarefree`, `sgZModRootCount_prime`, `sgZModRootCount_le_two_pow_primeFactors_card_of_squarefree` (CRT.lean/Remainder.lean) — `ρ` multiplicative, `ρ(p) = 1`/`2`, `ρ(d) ≤ 2^ω(d)`. |
| 3 | AP distribution law | **adapt** | `sgAPCount_sub_sgNu_mean_abs_le_two_pow_primeFactors_card` (SieveAP.lean) at `ℓ = 1` is exactly `\|A_d − x·sgNu(d)\| ≤ 2^ω(d)` — the progression condition `n ≡ a [MOD 1]` degenerates. The wrapper is thin (coprimality trivial, filter congruence); built on `card_residue_Icc_sub_le_one` (Remainder.lean), the exact equidistribution-of-integers input. |
| 4 | Explicit prime-reciprocal bounds | **verbatim** | `primeReciprocalSum` (Mertens.lean, the finite sum `Σ_{p≤⌊x⌋} 1/p`), `primeReciprocalSum_le_eight_log_log_add_twenty` (global), `primeReciprocalSum_sub_le_eight_log_log_ratio_add_eight_inv_log` (range form) — all machine-checked, all elementary. |
| 5 | Survivor predicate and count | **verbatim** | `sgSurvivor`, `sgSurvivorCount`, `sgSurvivor_iff_coprime_primorial` (AlmostPrime.lean). **Design decision: the Brun machine is built directly on `sgSurvivorCount` as a `Finset` expansion, not inside mathlib's `BoundingSieve` framework.** Justification: the framework is a quadratic-form (Selberg) upper-bound machine; the Brun truncation is orthogonal combinatorics over divisor sums, and the framework contributes nothing to it beyond the cardinality bridge, which already exists as the proved theorem `sgSurvivorCount_cast_eq_siftedSum` should it ever be wanted. |
| 6 | Primorial conventions | **verbatim, reconciled** | mathlib `primorial z` = product of primes `p ≤ z` — **inclusive**, matching both the literature's `P(y)` and `sgSurvivor`'s `p ≤ z`. The LowerBound `sieveProduct z` (primes `< z`) is the Chen machinery's convention and is not used here. Key API compilation-verified: `Prime.dvd_primorial_iff` (`p ∣ primorial n ↔ p ≤ n`), `squarefree_primorial`. |
| 7 | Möbius infrastructure | **verbatim (mathlib)** | compilation-verified: `ArithmeticFunction.moebius`, `moebius_apply_of_squarefree` (`μ n = (−1)^ω(n)`), `moebius_eq_zero_of_not_squarefree`. |
| 8 | Alternating binomial partial sums | **verbatim (mathlib)** | `Int.alternating_sum_range_choose_eq_choose` — compilation-verified at the pin: `Σ_{k≤m} (−1)^k C(n+1,k) = (−1)^m C(n,m)`. With `n = j−1` this *is* the truncation identity `(−1)^t C(j−1,t)`. Also present: `Finset.sum_powerset_neg_one_pow_card` — the full alternating powerset sum (Legendre-type identity for free). |
| 9 | `primeFactorsList` infrastructure | **verbatim** | `pow_le_list_prod_of_forall_le` (AlmostPrime.lean) and the mathlib API — the survivor-structure machinery for the endpoint corollary. |
| 10 | What the Selberg track does **not** give | — | Everything in `Sieve.lean`/`SelbergOptimal.lean`/`Denominator*.lean` is the quadratic-form upper-bound machine; no piece of it is a truncation inequality, and the denominator lower bounds have no use here (reconfirming the Brief 44 audit). The only cross-over is the density/root-count/distribution input layer (rows 1–3), which is direction-neutral. |
| 11 | Scan depth engineering | **verified** | `check.sh` covers `PsiQ2/*/*/*.lean`; new files sit exactly at `SophieGermain/LowerBound/` depth. No extension needed. |

**Missing, to be proved in this brief** (nothing else): the truncated Möbius divisor-sum
evaluation over divisors of the primorial (the sieve-theoretic packaging of row 8's
identity); the pointwise survivor-indicator comparison; the Legendre expansion of
`sgSurvivorCount`; the rearrangement/factorial tail bound; the Euler product lower
bound from row 4's input; the parameter assembly and endpoint.

The pre-audit picture is confirmed and slightly better than expected: rows 1–9 are all
present, row 8 in particular removes most of Workstream 3's algebraic cost. The brief's
real work is the sieve packaging (Workstream 4) and the asymptotic analysis
(Workstream 5).
