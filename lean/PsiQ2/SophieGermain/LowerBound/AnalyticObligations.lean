import PsiQ2.SophieGermain.LowerBound.WellFactorable

/-!
# The analytic obligations of the Chen route, separated (Brief 48, WS3)

**This file is a machine-checked catalogue of the analytic inputs the
literature consumes — `Prop` definitions only, no proofs, no proof attempts,
ever, in this brief.** The spec's hard constraint applies: nothing here is
implemented; each obligation is stated at the exact granularity the literature
uses it, with every quantifier, parameter restriction, and uniformity explicit.
The dependency graph among the obligations is documented in the per-obligation
docstrings and summarized in the file footer.

## The instance fixes

The Sophie Germain instance of [MS2017] §6, as documented in
`docs/sg_chen_bridge.md` §2.2 item 2: the admissible pair is the shifted forms
`L₁(n) = n+1`, `L₂(n) = 2n+3` (so that `L₁(n)` prime means `n+1 = p` prime and
`L₂(n) = 2p+1` is the Sophie Germain value), coefficients `u₁ = v₁ = 1`,
`u₂ = 2`, `v₂ = 3`, weights `ωₙ = 1`. Consequences used throughout:

- the determinant `u₂v₁ − u₁v₂ = −1`, so the coprimality condition
  `(r, u₂(u₂v₁−u₁v₂)) = 1` of Hypothesis 6.3(1) is exactly **`r` odd**;
- the domain `x ≤ n < 2x` reindexes to primes `p = n+1 ∈ [x+1, 2x+1)`;
- `u₁ = 1`, so the main-term density of Hypothesis 6.3(1) is `1/φ(r)` times the
  logarithmically weighted count.

The dyadic shifted shape is the **literature's exact granularity**; the
conversion to the project's direct `[1,x]`-indexed objects is elementary
reindexing bookkeeping, an L1 obligation recorded in the map — never silently
elided.

## What would discharge what (dependency graph, summary)

- **Large sieve** (`largeSieve_obligation`): independent — pure harmonic
  analysis, provable in principle with no arithmetic input; it is the engine
  inside the proofs of the distribution results, never consumed at L2 directly.
- **Siegel–Walfisz** (`siegelWalfisz_obligation`): independent of the large
  sieve — L-function zero-free-region input; handles small moduli in the
  decomposition proofs of the distribution results.
- **Type-I** (`typeI_obligation`): the one-sided bilinear distribution —
  in the literature proved from classical averaged distribution (it is
  essentially Bombieri–Vinogradov-strength input for the sequence).
- **Type-II** (`typeII_obligation`): the genuinely bilinear distribution —
  in the literature proved from the large sieve plus oscillation/cancellation
  inputs; strictly harder in kind, independent of type-I.
- **Well-factorable BV** (`wellFactorableBV_obligation`): Hypothesis 6.3(1)
  verbatim instance — in the literature assembled *from* type-I, type-II,
  Siegel–Walfisz (small moduli) and the large sieve (the gluing engine);
  depends on all four. **This is the critical obligation.**
- **Almost-prime distribution** (`almostPrimeDistribution_obligation`):
  Hypothesis 6.3(2) verbatim instance — the switched-sums input, type-II in
  kind but for the almost-prime values.
- **Non-concentration** (`nonConcentration_obligation`): Hypothesis 6.3(3)
  verbatim instance — a prime-number-theorem-scale asymptotic for the `Bⱼ`
  ranges; independent of the others.

No obligation here implies any L2 conclusion directly: every one of them passes
through the missing L3 span (the linear sieve machine with well-factorable
remainder), which is a named gap of the WS4 map.
-/

namespace PsiQ2

open Finset

noncomputable section

/-- **The dyadic shifted prime count of the MS instance**: primes
`p ∈ [x+1, 2x+1)` — the reindexing of `n ∈ [x, 2x)` via `p = n+1` — with
`r ∣ 2p+1`. For odd `r` the divisibility condition is the single residue class
`p ≡ −2⁻¹ (mod r)`, so this is a primes-in-arithmetic-progressions count at
exactly one admissible class; the inverse-free divisibility formulation is the
faithful one since no inverse need exist for even `r` (where the count is
empty anyway, `2p+1` being odd). -/
def msPrimeAPCount (x r : ℕ) : ℕ :=
  ((Finset.Ico (x + 1) (2 * x + 1)).filter fun p => p.Prime ∧ r ∣ 2 * p + 1).card

/-- **The logarithmically weighted main-term mass**: `Σ_{x ≤ n < 2x}
1/log(n+1)` — the `ω ≡ 1`, `u₁ = 1` instance of the weighted count in
Hypothesis 6.3(1)'s main term. -/
noncomputable def msLogWeightSum (x : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ico x (2 * x), (1 : ℝ) / Real.log (n + 1)

/-- **The part-(1) remainder at modulus `r`**: the instance count minus its
main term `(1/φ(r))·Σ 1/log(n+1)`. This is the exact quantity weighted by the
well-factorable coefficients in Hypothesis 6.3(1). -/
noncomputable def msRemainder (x r : ℕ) : ℝ :=
  (msPrimeAPCount x r : ℝ) - (1 / (Nat.totient r : ℝ)) * msLogWeightSum x

/-- **The weighted remainder sum of Hypothesis 6.3(1)**: over odd squarefree
`r` below the level `D` (real), weighted by `λ`. The oddness is the instance's
coprimality condition `(r, u₂(u₂v₁−u₁v₂)) = (r, 2) = 1`; the squarefreeness is
the paper's `μ(r)²` factor, here as a filter — the two are identical on the
support. The sum range `⌊D⌋₊ + 1` exactly covers the support of any `λ`
well-factorable of level `D`: the convolution factors vanish past their
supports, so `λ(d) = 0` for integer `d > D`, i.e. `d ≥ ⌊D⌋₊ + 1`. -/
noncomputable def msWeightedRemSum (x : ℕ) (lam : ℕ → ℝ) (D : ℝ) : ℝ :=
  ∑ r ∈ (Finset.range (⌊D⌋₊ + 1)).filter (fun r => Odd r ∧ Squarefree r),
    lam r * msRemainder x r

/-- **The prime-range indicator** `1_{p ∈ [lo, hi)}` as a real coefficient
function — the first factor of the convolution coefficient shapes of
Hypothesis 6.3(1). -/
def primeRangeIndicator (lo hi : ℝ) : ℕ → ℝ :=
  fun p => if p.Prime ∧ lo ≤ (p : ℝ) ∧ (p : ℝ) < hi then 1 else 0

end

attribute [local instance] Classical.propDecidable

/-- The logarithmic integral — the main term of prime distribution in
arithmetic progressions. -/
noncomputable def logIntegral (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, (Real.log t)⁻¹

/-- Primes `p ≤ x` in the residue class `a` modulo `q` — the initial-segment
count of the classical distribution statements. -/
def primeCountAP (x q a : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter fun p => p.Prime ∧ p ≡ a [MOD q]).card

/-- **OBLIGATION: the large sieve inequality** (additive form).

*Literature anchor*: the classical large sieve, e.g. [FI2010] chapter 7 — in
the exact granularity consumed: for **every** coefficient sequence supported
in a window of length `N`, the mean-square of the additive sums over the
Farey points of order `Q` is controlled by `(N + Q²)` times the mean-square of
the coefficients. The quantifier structure — for all sequences, with the
constant uniform in everything but the lengths — is the entire content; no
per-sequence or per-modulus variant is interchangeable with it.

*Constant shape*: stated at `(N + Q²)`; the sharp modern value `N − 1 + Q²`
is recorded here as a refinement no consumer of this project requires — the
obligation is the inequality at this classical shape.

*What consumes it*: nothing at L2 — it is the engine inside the *proofs* of
the distribution obligations (type-II and the well-factorable assembly). It
never touches the sieve-output layer directly.

*What would discharge it*: pure harmonic analysis — provable in principle
with no arithmetic input, independent of every other obligation in this file.
Declared as a `Prop`; never proved in this brief. -/
def largeSieve_obligation : Prop :=
  ∀ N Q M : ℕ, 1 ≤ N → 1 ≤ Q → ∀ a : ℕ → ℂ,
    (∀ n : ℕ, n ∉ Finset.Ico M (M + N) → a n = 0) →
      ∑ q ∈ Finset.Icc 1 Q, ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
        ‖∑ n ∈ Finset.Ico M (M + N),
          a n * Complex.exp (↑(2 * Real.pi * h * n / q : ℝ) * Complex.I)‖ ^ 2
        ≤ (N + Q ^ 2 : ℝ) *
          ∑ n ∈ Finset.Ico M (M + N), ‖a n‖ ^ 2

/-- **OBLIGATION: Siegel–Walfisz** — distribution of primes in arithmetic
progressions at small moduli, pointwise in the modulus.

*Literature anchor*: the classical Siegel–Walfisz theorem, in the exact
granularity consumed by the decomposition proofs: for **every** exponent `A`,
uniformly for **all** moduli `q ≤ (log x)^A` and all coprime classes, the
prime count in the class matches `li(x)/φ(q)` with error saving a
`exp(−c√log x)` factor. The quantifier structure is the content: **pointwise
in `q`** (not averaged), but only in the **small-modulus range** — the two
restrictions together are exactly what makes this neither interchangeable
with the averaged distribution obligations nor sufficient for them.

*What consumes it*: the small-modulus cutoffs inside the proofs of the
well-factorable and type-II obligations — never anything at L2 directly.

*What would discharge it*: zero-free regions for Dirichlet `L`-functions —
deep analytic input, independent of the large sieve. Declared as a `Prop`;
never proved in this brief. Note the ineffectivity documented in
`docs/sg_chen_bridge.md` §2.2 item 4: the constants are not effectively
computable in the literature, and no effectivity is asserted here either. -/
def siegelWalfisz_obligation : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ x₀ : ℕ,
    ∀ x : ℕ, x₀ ≤ x → ∀ q a : ℕ, 1 ≤ q → (q : ℝ) ≤ (Real.log x) ^ A →
      Nat.Coprime a q →
        |(primeCountAP x q a : ℝ) - logIntegral x / (Nat.totient q : ℝ)| ≤
          C * x * Real.exp (-c * Real.sqrt (Real.log x))

/-- **The bilinear remainder sum of the instance** — remainders along odd
squarefree product moduli `m·n`, weighted by coefficient systems on the factor
ranges. The modulus restriction is the instance's verbatim one: odd (the
coprimality condition) and squarefree (the `μ²` factor). This is the exact
shape into which the weighted remainder of Hypothesis 6.3(1) is decomposed by
the convolution factorisation — the WS2 algebra
(`weighted_remainder_factorisation`) is the machine-checked form of that
step. -/
noncomputable def msBilinearRemSum (x : ℕ) (α β : ℕ → ℝ) (M N : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
    (if Odd (m * n) ∧ Squarefree (m * n) then α m * β n * msRemainder x (m * n) else 0)

/-- **OBLIGATION: type-I distribution** — the one-sided bilinear shape.

*Granularity*: for every decomposition with `M·N` at the distribution level,
for **every** 1-bounded coefficient system `α` supported below `M`, the
bilinear remainder sum with the **trivial second coefficient** is controlled
at the `(log x)⁻¹⁰` scale. The triviality of the second coefficient is the
entire difference from type-II: the inner `n`-sum then collapses to a
classical averaged-distribution quantity, which is why the literature proves
this side from Bombieri–Vinogradov-strength input rather than from the large
sieve.

*Uniformity, explicit*: the bound is uniform in the coefficient system and
the decomposition — the `∀ α, ∀ M, N` sit **inside** `∀ x`, and the scale is
relative to `x`. No pointwise-in-modulus reading of this obligation is
correct: the sum over `n` is exactly what distinguishes it.

*What would discharge it*: classical averaged distribution of primes in
progressions (Bombieri–Vinogradov-strength input for the instance sequence).
Independent of type-II in the literature's architecture. Declared as a
`Prop`; never proved in this brief. -/
def typeI_obligation : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 10 → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ M N : ℕ, (M : ℝ) * N ≤ (x : ℝ) ^ (1 / 2 - ε) → ∀ α : ℕ → ℝ,
      (∀ m : ℕ, |α m| ≤ 1) → (∀ m : ℕ, M < m → α m = 0) →
        |msBilinearRemSum x α (fun _ => 1) M N| ≤
          x / (Real.log x) ^ 10

/-- **OBLIGATION: type-II distribution** — the genuinely bilinear shape.

*Granularity*: for every decomposition with both factors **localized away
from the edges** (`x^δ ≤ M, N`) and the product at the distribution level,
for **every** pair of 1-bounded supported coefficient systems, the bilinear
remainder sum is controlled at the `(log x)⁻¹⁰` scale. The edge localization
is the exact literature shape: type-II arguments control the middle range,
and the extreme decompositions are instead absorbed by type-I input — the two
obligations are complementary, not redundant.

*Uniformity, explicit*: uniform in both coefficient systems and the
decomposition, inside `∀ x`. Neither coefficient is trivial — this is what
makes the obligation strictly harder in kind than type-I: it is not a
primes-in-progressions statement at all but cancellation in the bilinear form
itself.

*What would discharge it*: the large sieve plus oscillation/cancellation
input for the sequence. Declared as a `Prop`; never proved in this brief. -/
def typeII_obligation : Prop :=
  ∀ ε δ : ℝ, 0 < ε → ε < 1 / 10 → 0 < δ → δ < 1 / 10 → ∃ x₀ : ℕ,
    ∀ x : ℕ, x₀ ≤ x → ∀ M N : ℕ,
      (M : ℝ) * N ≤ (x : ℝ) ^ (1 / 2 - ε) →
      (x : ℝ) ^ δ ≤ M → (x : ℝ) ^ δ ≤ N →
      ∀ α β : ℕ → ℝ,
        (∀ m : ℕ, |α m| ≤ 1) → (∀ n : ℕ, |β n| ≤ 1) →
        (∀ m : ℕ, M < m → α m = 0) → (∀ n : ℕ, N < n → β n = 0) →
          |msBilinearRemSum x α β M N| ≤
            x / (Real.log x) ^ 10

/-- **OBLIGATION: well-factorable Bombieri–Vinogradov — the critical one.**
Hypothesis 6.3(1) of [MS2017], verbatim instance, both coefficient shapes:

1. for **every** `λ` well-factorable of level `x^{1/2−ε}` — the pointwise
   1-bounded MS strengthening, matching the paper's inline definition exactly —
   the weighted remainder sum is controlled at the `(log x)⁻¹⁰` scale;
2. for every convolution form `λ = 1_{p ∈ [P,P')} ∗ λ'` with `λ'`
   well-factorable of level `x^{1/2−ε}/P` and `2P ≥ P' ≥ P ∈ [x^{1/10},
   x^{1/3−ε}]` — the exact ranges verbatim — the same control.

*Uniformity, explicit and load-bearing*: the weight `λ` is quantified
**inside** `∀ x` — the estimate holds uniformly over the coefficient systems,
which is exactly what the sieve application requires (the systems themselves
depend on `x` and on the decomposition). The absolute value is of the **whole
weighted sum** — cancellation across moduli is the content; a sum of absolute
remainders is a strictly stronger, different, and incorrect-at-this-level
statement. The moduli are odd (the instance's coprimality condition) and
squarefree (the paper's `μ(r)²`), with no further restriction — in particular
no restriction to divisors of the sieve product is part of the obligation,
though only such moduli are consumed. The convolution-form sum is taken to
twice the level because the composite support reaches `P'·(level/P) ≤
2·level`; the range covers the support exactly.

*What consumes it*: the L3 span — the linear sieve with well-factorable
remainder — nothing else. It never touches the weighted Chen inequality
directly.

*What would discharge it*: the literature assembles it from type-I, type-II,
the large sieve, and Siegel–Walfisz — the dependency documented in the file
header. Declared as a `Prop`; never proved in this brief. **This is the
obligation whose absence is the tier-2 rock.** -/
def wellFactorableBV_obligation : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 10 → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    (∀ lam : ℕ → ℝ, MSWellFactorable lam ((x : ℝ) ^ (1 / 2 - ε)) →
      |msWeightedRemSum x lam ((x : ℝ) ^ (1 / 2 - ε))| ≤
        x / (Real.log x) ^ 10) ∧
    ∀ P P' : ℝ, 2 * P ≥ P' → P' ≥ P →
      (x : ℝ) ^ ((1 : ℝ) / 10) ≤ P → P ≤ (x : ℝ) ^ (1 / 3 - ε) →
      ∀ lam' : ℕ → ℝ, MSWellFactorable lam' ((x : ℝ) ^ (1 / 2 - ε) / P) →
        |msWeightedRemSum x (dirichletConv (primeRangeIndicator P P') lam')
          (2 * (x : ℝ) ^ (1 / 2 - ε))| ≤
          x / (Real.log x) ^ 10

/-- **The first almost-prime range `B₁`** of Hypothesis 6.3(2), verbatim
instance: triples `p₁p₂p₃` with `x^{1/10} ≤ p₁ < x^{1/3−ε}`,
`x^{1/3−ε} ≤ p₂ ≤ (L₂(2x)/p₁)^{1/2}`, `p₃ ≥ x^{1/10}` — for the instance
`L₂(2x) = 4x+3`. The square-root bound on `p₂` is written in the exactly
equivalent squared form `p₂²·p₁ ≤ 4x+3` (both sides positive), and the
transformation is documented here rather than silent. -/
def msInB1 (x : ℕ) (ε : ℝ) (n : ℕ) : Prop :=
  ∃ p1 p2 p3 : ℕ, n = p1 * p2 * p3 ∧ p1.Prime ∧ p2.Prime ∧ p3.Prime ∧
    (x : ℝ) ^ ((1 : ℝ) / 10) ≤ p1 ∧ (p1 : ℝ) < (x : ℝ) ^ (1 / 3 - ε) ∧
    (x : ℝ) ^ (1 / 3 - ε) ≤ p2 ∧ (p2 : ℝ) ^ 2 * p1 ≤ 4 * x + 3 ∧
    (x : ℝ) ^ ((1 : ℝ) / 10) ≤ p3

/-- **The second almost-prime range `B₂`** of Hypothesis 6.3(2), verbatim
instance: both `p₁, p₂ ≥ x^{1/3−ε}` with `p₁ ≤ p₂`, same remaining
conditions as `B₁`. -/
def msInB2 (x : ℕ) (ε : ℝ) (n : ℕ) : Prop :=
  ∃ p1 p2 p3 : ℕ, n = p1 * p2 * p3 ∧ p1.Prime ∧ p2.Prime ∧ p3.Prime ∧
    (x : ℝ) ^ (1 / 3 - ε) ≤ p1 ∧ p1 ≤ p2 ∧
    (p2 : ℝ) ^ 2 * p1 ≤ 4 * x + 3 ∧
    (x : ℝ) ^ ((1 : ℝ) / 10) ≤ p3

/-- **The switched count**: integers `n ∈ [x, 2x)` with `r ∣ L₁(n)` and
`L₂(n)` in the almost-prime range — the instance of the summed quantity of
Hypothesis 6.3(2). Note the modulus divides the *first* linear form: the
sieving roles are switched, exactly as the paper's switching argument
requires. -/
def msSwitchedCount (x r : ℕ) (B : ℕ → Prop) [DecidablePred B] : ℕ :=
  ((Finset.Ico x (2 * x)).filter fun n => r ∣ (n + 1) ∧ B (2 * n + 3)).card

/-- The total mass of the almost-prime range over the dyadic interval —
the instance of the unweighted main-term count `Σ_{x≤n<2x, L₂(n) ∈ Bⱼ} ωₙ`. -/
def msBTotal (x : ℕ) (B : ℕ → Prop) [DecidablePred B] : ℕ :=
  ((Finset.Ico x (2 * x)).filter fun n => B (2 * n + 3)).card

/-- The instance density `φ_{L₂}(r) = φ(2r)/φ(2) = φ(2r)` — the paper's
definition `φ_L(q) = φ(|l₁|q)/φ(|l₁|)` at `l₁ = 2`, verbatim. -/
def msPhiL2 (r : ℕ) : ℕ := Nat.totient (2 * r)

/-- **The part-(2) remainder at modulus `r`** for the almost-prime range `B`:
the switched count minus its main term `(1/φ_{L₂}(r))` times the total. -/
noncomputable def msSwitchedRemainder (x r : ℕ) (B : ℕ → Prop) [DecidablePred B] : ℝ :=
  (msSwitchedCount x r B : ℝ) - (1 / (msPhiL2 r : ℝ)) * msBTotal x B

/-- **The weighted switched remainder sum** of Hypothesis 6.3(2) — same
modulus restriction and level-support coverage as `msWeightedRemSum`. -/
noncomputable def msSwitchedWeightedRemSum (x : ℕ) (B : ℕ → Prop) [DecidablePred B]
    (lam : ℕ → ℝ) (D : ℝ) : ℝ :=
  ∑ r ∈ (Finset.range (⌊D⌋₊ + 1)).filter (fun r => Odd r ∧ Squarefree r),
    lam r * msSwitchedRemainder x r B

/-- **OBLIGATION: almost-prime distribution** — Hypothesis 6.3(2), verbatim
instance, both ranges. For **every** `λ` well-factorable of level `x^{1/2−ε}`,
the weighted switched remainder sums for `B₁` and `B₂` are controlled at the
`(log x)⁻¹⁰` scale.

*Uniformity, explicit*: same load-bearing structure as the critical
obligation — the weight inside `∀ x`, the absolute value of the whole
weighted sum (cancellation across moduli), moduli odd squarefree with no
sieve-product restriction. This obligation is **type-II in kind**: the
values `L₂(n) ∈ Bⱼ` are almost-primes, and their distribution across the
residue classes of the switched modulus is bilinear information, not
primes-in-progressions information. Strictly harder than anything type-I
discharges.

*What consumes it*: the L3 span applied to the switched sums `T₁, T₂` at the
sifting level `x^{1/6}` — a *different* level than the main sieve, documented
in `docs/sg_chen_bridge.md` O3. Declared as a `Prop`; never proved in this
brief. -/
def almostPrimeDistribution_obligation : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 10 → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ lam : ℕ → ℝ, MSWellFactorable lam ((x : ℝ) ^ (1 / 2 - ε)) →
      (|msSwitchedWeightedRemSum x (fun n => msInB1 x ε n) lam ((x : ℝ) ^ (1 / 2 - ε))| ≤
          x / (Real.log x) ^ 10) ∧
      (|msSwitchedWeightedRemSum x (fun n => msInB2 x ε n) lam ((x : ℝ) ^ (1 / 2 - ε))| ≤
          x / (Real.log x) ^ 10)

/-- **The count of almost-prime range values** in the instance's value
interval `[L₂(x), L₂(2x)) = [2x+3, 4x+3)` — the right-hand-side normalizing
count of Hypothesis 6.3(3), whose density asymptotic is the paper's equation
(6.3). -/
def msBValueCount (x : ℕ) (B : ℕ → Prop) [DecidablePred B] : ℕ :=
  ((Finset.Ico (2 * x + 3) (4 * x + 3)).filter B).card

/-- **OBLIGATION: non-concentration** — Hypothesis 6.3(3), verbatim instance.
For every constant `c > 0` (the `1 + o(1)` of the paper, written in the
explicitly quantified form), eventually both `Bⱼ`-masses are at most `(1+c)`
times the normalized value count. The instance simplifications are exact:
`φ(u₂) = φ(2) = 1` and `Σ_{x≤n<2x} ωₙ = x` for `ω ≡ 1`, so the paper's factor
`|Bⱼ ∩ [L₂(x), L₂(2x))|/φ(u₂) · (1/x)·Σωₙ` is exactly the value count — no
content is hidden in the simplification, and the docstring records the
algebra: `(1/1)·(1/x)·x = 1`.

*What consumes it*: the numerology of the correction terms in the sieve
assembly — the `δ(Bⱼ)` densities enter the final positivity computation.
It is itself a prime-number-theorem-scale asymptotic for the `Bⱼ` ranges —
deep but independent of the distribution obligations. Declared as a `Prop`;
never proved in this brief. -/
def nonConcentration_obligation : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 10 → ∀ c : ℝ, 0 < c → ∃ x₀ : ℕ,
    ∀ x : ℕ, x₀ ≤ x →
      ((msBTotal x (fun n => msInB1 x ε n) : ℝ) ≤
          (1 + c) * msBValueCount x (fun n => msInB1 x ε n)) ∧
      ((msBTotal x (fun n => msInB2 x ε n) : ℝ) ≤
          (1 + c) * msBValueCount x (fun n => msInB2 x ε n))

end PsiQ2
