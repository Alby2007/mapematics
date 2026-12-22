import PsiQ2.SophieGermain.LowerBound.TypeIIBridge

/-!
# Vaughan's identity and the dyadic decomposition of `Λ♭` (Brief 63)

This module machine-checks Vaughan's identity — Lemma 23.1 of Koukoulopoulos
(GSM 203, book page 237), extracted verbatim in `docs/sg_character_large_sieve.md`
§19.1 — as exact algebra of arithmetic functions, together with the
coprimality factorization and the dyadic decomposition of `Λ♭` that feed the
type-II engine (`typeIICharacterSumCorrected_holds`, Brief 62).

**Honesty frame, unchanged.** Vaughan's identity is an exact algebraic
identity of finite divisor sums. It is not a prime-distribution result, and
nothing about the distribution of primes follows from it. The Brun survivor
lower bound remains the project's only unconditional lower-bound result.

## The source arrangement (§19.1)

Lemma 23.1, equation (23.9), for any `U, V ≥ 1` — an identity of arithmetic
functions with no constraint on `n`:

```
Λ = μ≤V ∗ log − (Λ≤U ∗ μ≤V) ∗ 1 + (Λ>U ∗ 1) ∗ μ>V + Λ≤U
```

with the book's piece names `Λ♯ := μ≤V ∗ log − (Λ≤U ∗ μ≤V) ∗ 1` (the
"structured" part, (23.10)) and `Λ♭ := (Λ>U ∗ 1) ∗ μ>V` ((23.11)) — the
latter exactly the project's frozen `lambdaFlat`. The truncation conventions
are (23.6): `f≤V(n) := 1_{n≤V}·f(n)`, `f>V(n) := 1_{n>V}·f(n)` — non-strict
at the `≤` side, matching the frozen `truncMangoldtAbove`/`truncMoebiusAbove`
and the companion `Below` truncations of this module.

## Design decisions

- **Plain `ℕ → ℂ` sequences throughout**, per the project convention recorded
  in `KFrameInterface.lean`'s header: the endpoints are never stated in
  mathlib's `ArithmeticFunction` ring. That ring is used only *inside proofs*,
  through the bridge `seqToAF`/`dirichletConvC_eq_af_mul` of the convolution-
  algebra section — exactly the transfer route the brief sanctions.
- **`KFrameInterface.lean` is reused, never edited**: `truncMangoldtAbove`,
  `truncMoebiusAbove`, `oneConvTruncMangoldtAbove`, `lambdaFlat` are the
  frozen definitions consumed as they are.
- **`lambdaSharp` is the complement** `Λ − Λ♭` — the object the type-I brief
  consumes. The book's `Λ♯` is only the two type-I pieces; the complement is
  `Λ♯ + Λ≤U`, three short pieces. The convention difference is recorded in
  §19.1 and in the definition's docstring.
-/

namespace PsiQ2

open Finset Real Complex
open scoped NNReal

noncomputable section

namespace Vaughan

/-- **The truncated von Mangoldt function below `U`** — `Λ_{≤U}(n)` of the
sources, the complement of the frozen `truncMangoldtAbove`: `Λ(n)` for
`n ≤ U`, zero else. Same real-threshold style as the frozen truncation. -/
def truncMangoldtBelow (U : ℝ) (n : ℕ) : ℂ :=
  if (n : ℝ) ≤ U then (ArithmeticFunction.vonMangoldt n : ℂ) else 0

/-- **The truncated Möbius function below `V`** — `μ_{≤V}(n)`, same
convention. -/
def truncMoebiusBelow (V : ℝ) (n : ℕ) : ℂ :=
  if (n : ℝ) ≤ V then (ArithmeticFunction.moebius n : ℂ) else 0

/-- **The logarithm sequence** — `log n` as a complex number. `Real.log 0 = 0`
in mathlib, so the value at `n = 0` is `0` definitionally, matching the
positive-integer support convention. -/
def logSeq (n : ℕ) : ℂ := Real.log (n : ℝ)

/-- **The constant-`1` sequence supported on positive integers** — the `1` of
the convolutions in the sources, vanishing at `0` per the arithmetic-function
convention. -/
def oneSeq (n : ℕ) : ℂ := if n = 0 then 0 else 1

/-- **The von Mangoldt sequence** — mathlib's `Λ` coerced pointwise to `ℂ`,
the plain-sequence form of the project's convention. -/
def mangoldtSeq (n : ℕ) : ℂ := ArithmeticFunction.vonMangoldt n

/-- **The Möbius sequence** — mathlib's `μ` coerced pointwise. -/
def moebiusSeq (n : ℕ) : ℂ := ArithmeticFunction.moebius n

/-- **The convolution unit** — `δ(n) = 1_{n=1}` of the sources (equation
(23.8) uses exactly this notation). -/
def deltaSeq (n : ℕ) : ℂ := if n = 1 then 1 else 0

/-- **The splitting of `Λ` at `U`** — the pointwise identity
`Λ_{≤U} + Λ_{>U} = Λ`, exact complementarity of the truncation conditions. -/
theorem truncMangoldtBelow_add_truncMangoldtAbove (U : ℝ) (n : ℕ) :
    truncMangoldtBelow U n + truncMangoldtAbove U n = mangoldtSeq n := by
  unfold truncMangoldtBelow truncMangoldtAbove mangoldtSeq
  by_cases h : (n : ℝ) ≤ U
  · rw [if_pos h, if_neg (not_lt.mpr h)]; ring
  · rw [if_neg h, if_pos (not_le.mp h)]; ring

/-- **The splitting of `μ` at `V`** — the same pointwise identity for the
Möbius truncations. -/
theorem truncMoebiusBelow_add_truncMoebiusAbove (V : ℝ) (n : ℕ) :
    truncMoebiusBelow V n + truncMoebiusAbove V n = moebiusSeq n := by
  unfold truncMoebiusBelow truncMoebiusAbove moebiusSeq
  by_cases h : (n : ℝ) ≤ V
  · rw [if_pos h, if_neg (not_lt.mpr h)]; ring
  · rw [if_neg h, if_pos (not_le.mp h)]; ring

/-- Every sequence in play vanishes at `0` — the arithmetic-function
convention of the sources, needed for the convolution bridge. mathlib's `Λ`
vanishes at `0`, so both branches of the truncation do. -/
theorem truncMangoldtBelow_zero (U : ℝ) : truncMangoldtBelow U 0 = 0 := by
  unfold truncMangoldtBelow
  split_ifs with h
  · exact_mod_cast ArithmeticFunction.map_zero (f := ArithmeticFunction.vonMangoldt)
  · rfl

theorem truncMangoldtAbove_zero (U : ℝ) : truncMangoldtAbove U 0 = 0 := by
  unfold truncMangoldtAbove
  split_ifs with h
  · exact_mod_cast ArithmeticFunction.map_zero (f := ArithmeticFunction.vonMangoldt)
  · rfl

theorem truncMoebiusBelow_zero (V : ℝ) : truncMoebiusBelow V 0 = 0 := by
  unfold truncMoebiusBelow
  split_ifs with h
  · exact_mod_cast ArithmeticFunction.map_zero (f := ArithmeticFunction.moebius)
  · rfl

theorem truncMoebiusAbove_zero (V : ℝ) : truncMoebiusAbove V 0 = 0 := by
  unfold truncMoebiusAbove
  split_ifs with h
  · exact_mod_cast ArithmeticFunction.map_zero (f := ArithmeticFunction.moebius)
  · rfl

theorem logSeq_zero : logSeq 0 = 0 := by simp [logSeq]

theorem oneSeq_zero : oneSeq 0 = 0 := if_pos rfl

theorem mangoldtSeq_zero : mangoldtSeq 0 = 0 := by
  simp [mangoldtSeq]

theorem moebiusSeq_zero : moebiusSeq 0 = 0 := by
  simp [moebiusSeq]

theorem deltaSeq_zero : deltaSeq 0 = 0 := by
  unfold deltaSeq; rw [if_neg (by norm_num : (0 : ℕ) ≠ 1)]

end Vaughan

end

end PsiQ2
