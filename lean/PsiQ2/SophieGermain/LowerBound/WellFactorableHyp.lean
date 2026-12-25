import PsiQ2.SophieGermain.LowerBound.AnalyticObligations

/-!
# The distribution hypothesis `H` for the `3/11` route (Brief 104, WS3)

**Definitions only; no theorems.** This file states, as a named `Prop`, the distribution
hypothesis that Job 1 of the `3/11` route (notes §59) will assume: the sieve remainders of the
project's sequence `{2p + 1 : p ∈ (x, 2x]}` are small on average when weighted by **bilinear
coefficients of level `x^{θ−ε}` in the form of Iwaniec's Theorem 1**. It is registered as an
obligation and it is **open**: no proof is known to us.

**The source of the shape.** H. Iwaniec, *A new form of the error term in the linear sieve*,
Acta Arith. 37 (1980) 307–320, Theorem 1 (p. 309). For `0 < ε < 1/3`, `M, N > 1`, `D = MN`
and `2 ⩽ z ⩽ D^{1/2}`, the linear sieve holds with the remainder (9)
`R^±(𝒜, M, N) = Σ_{l < exp(8ε^{−3})} Σ_{m < M, m | P(z)} Σ_{n < N, n | P(z)} a_{m,l} b_{n,l} r(𝒜, mn)`,
with coefficients depending at most on `M, N, ε` and bounded by 1 in absolute value; the
estimates remain true when the variables are constrained by `mn | P(z)`. The user of the
theorem chooses the split `D = MN`.

**How `H` is read from it** (notes §59.3):
- `r(𝒜, d)` is `msRemainder x d`, the remainder of every sieve statement of the project on
  `{2p + 1}` (`ChenMainTerms.sieveRemainder_seqA`: `sieveRemainder (seqA x) … S =
  msRemainder x (∏ S)`), with main term `msLogWeightSum x / φ(d)`;
- the constraint `mn | P(z)` is used: the sum runs over coprime `m, n`, each squarefree with
  odd prime factors below `z`, so that `mn` is a squarefree divisor of `P(z)`;
- the `l`-sum has at most `exp(8ε^{−3})` terms, a number depending only on `ε`, so one
  bilinear form per `l` suffices;
- the split is **chosen by the hypothesis** (an exponent `μ` with `M = ⌈x^μ⌉`,
  `N = ⌈x^{θ−ε−μ}⌉`), exactly as Theorem 1 lets its user choose `M` and `N`. A version for
  **every** split would contain, at `M = 2`, a level-`θ` statement with arbitrary bounded
  coefficients (absolute values of the remainders over `z`-smooth moduli), which no opened
  theorem gives above level ½, even for a fixed class;
- `z ⩽ x^{(θ−ε)/2}` is Theorem 1's `z ⩽ D^{1/2}`.

**Why it is plausible.** For a **fixed** integer class `a`, the analogues hold above level
½: Bombieri–Friedlander–Iwaniec, Acta Math. 156 (1986), Theorem 10 (p. 209), level
`x^{4/7−ε}` for well-factorable weights; Maynard, arXiv:2006.07088, Theorems 1.1 (level
`x^{3/5−ε}`, triply well-factorable weights) and 1.2 (level `x^{7/12−ε}`, Iwaniec's upper
linear-sieve weights); Lichtman, arXiv:2309.08522, Proposition 6.6 (between `7/12` and
`66/107` for Iwaniec's modified weights). Here `q | 2p + 1` puts `p` in the class
`−2̄ (mod q)`, which depends on `q`, and **no proof is known to us for that class** (notes
§58.2, §59.4).

**The level needed.** Brief 104's WS1 (notes §59.1, by interval computation, not in Lean):
at `α = β = 3/11` with the switched sums at level ½, the lower sieve needs level
`θ ⩾ 289/500` for the full budget at grid resolution `1/400` (`577/1000` at `1/800`). With
`β = α` the `S₂` sum is empty, so the upper sieve is not used on `{2p + 1}`.

Nothing here is proved, and nothing here is evidence for `H`, for `3/11`, or for the Sophie
Germain conjecture.
-/

namespace PsiQ2

open Finset

namespace WellFactorableHyp

/-- **Iwaniec's coefficient conditions** (Theorem 1, p. 309) for one sequence of length `M`
with sifting limit `z`: `|a m| ⩽ 1` for every `m`, and `a m ≠ 0` only for `1 ⩽ m < M` with
`m` squarefree and every prime factor of `m` odd and below `z` (that is, `m | P(z)` for the
odd primes `P`, the sifting set of the project's `{2p + 1}` sieve). -/
def IwaniecCoeff (z : ℝ) (M : ℕ) (a : ℕ → ℝ) : Prop :=
  ∀ m : ℕ, |a m| ≤ 1 ∧
    (a m ≠ 0 → 1 ≤ m ∧ m < M ∧ Squarefree m ∧
      ∀ q : ℕ, q.Prime → q ∣ m → q ≠ 2 ∧ (q : ℝ) < z)

/-- **The bilinear remainder** `Σ_{m < M} Σ_{n < N, (m, n) = 1} a_m b_n r(𝒜_x, mn)` for the
project's sequence `𝒜_x = {2p + 1 : p ∈ (x, 2x] prime}`, with `r(𝒜_x, d) = msRemainder x d`
(the count of `p ∈ (x, 2x]` with `d | 2p + 1`, minus `msLogWeightSum x / φ(d)`). The
coprimality is Iwaniec's constraint `mn | P(z)`. -/
noncomputable def bilinearRemainder (x M N : ℕ) (a b : ℕ → ℝ) : ℝ :=
  ∑ m ∈ range M, ∑ n ∈ (range N).filter (fun n => Nat.Coprime m n),
    a m * b n * msRemainder x (m * n)

/-- The first length `M = ⌈x^μ⌉`. -/
noncomputable def splitM (x : ℕ) (μ : ℝ) : ℕ := ⌈(x : ℝ) ^ μ⌉₊

/-- The second length `N = ⌈x^{θ − ε − μ}⌉`, so that `MN ≈ x^{θ−ε}`. -/
noncomputable def splitN (x : ℕ) (θ ε μ : ℝ) : ℕ := ⌈(x : ℝ) ^ (θ - ε - μ)⌉₊

end WellFactorableHyp

open WellFactorableHyp

/-- **OBLIGATION (open): the well-factorable level `θ` for `{2p + 1}`**, the distribution
hypothesis `H` of the `3/11` route (notes §59.3). For every `ε > 0` there is a split exponent
`0 < μ < θ − ε` such that for every `A > 0`, eventually in `x`, for every sifting limit
`z ⩽ x^{(θ−ε)/2}` and all coefficients `a`, `b` satisfying Iwaniec's conditions with lengths
`M = ⌈x^μ⌉` and `N = ⌈x^{θ−ε−μ}⌉`,
`|Σ_{m < M} Σ_{n < N, (m, n) = 1} a_m b_n r(𝒜_x, mn)| ⩽ C·X₁(x)/(log x)^A`,
where `X₁ = msLogWeightSum` and `C` depends on `ε` and `A` only.

It is the remainder hypothesis of Iwaniec's Theorem 1 (Acta Arith. 37 (1980), p. 309) for the
project's sequence, with the split chosen by the hypothesis. The lower and upper sieves may
use it at different levels: it is parameterised by `θ` and is meant to be used once per sieve.

**Open.** For a fixed integer class the analogues are Bombieri–Friedlander–Iwaniec Theorem 10
(level `4/7`), Maynard's Theorems 1.1–1.2 (levels `3/5` and `7/12`) and Lichtman's
Proposition 6.6 (up to `66/107`). Here the class is `−2̄ (mod q)`, which depends on `q`, and
**no proof is known to us**. Every opened proof above level ½ uses the Deshouillers–Iwaniec
bounds for sums of Kloosterman sums (notes §58.1, §59.5). No theorem of the library concludes
it, and no theorem assumes it yet. -/
def wellFactorableLevel_obligation (θ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ μ : ℝ, 0 < μ ∧ μ < θ - ε ∧
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
      ∀ z : ℝ, z ≤ (x : ℝ) ^ ((θ - ε) / 2) →
      ∀ a b : ℕ → ℝ, IwaniecCoeff z (splitM x μ) a → IwaniecCoeff z (splitN x θ ε μ) b →
        |bilinearRemainder x (splitM x μ) (splitN x θ ε μ) a b| ≤
          C * msLogWeightSum x / Real.log x ^ A

end PsiQ2
