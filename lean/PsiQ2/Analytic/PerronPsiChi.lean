import PsiQ2.Analytic.PerronDirichlet
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Perron's formula for `ψ(x, χ)` (Brief 84, WS4)

`perronDirichlet` (WS2) applied to `f = χΛ` with `θ = 0`, `A = 1`, `C = 1`, on the line
`α = 1 + 1/log x`, where `x^α = e·x` and `x^{α-1} = e`. On `Re s > 1` the Dirichlet series
of `χΛ` is `-L'/L(s, χ)` (mathlib's `DirichletCharacter.LSeries_twist_vonMangoldt_eq`), so

  `ψ(x, χ) = (1/2π) ∫_{-T}^{T} (-L'/L)(α + it, χ) x^{α+it}/(α+it) dt + O(x (log x)²/T + log x)`

for every Dirichlet character of every modulus, with an absolute constant. This is the
starting point of the explicit formula (GSM 203, the proof of Theorem 11.3, pp. 114–115).

Unconditional: the integral is on `Re s > 1`; no zero of any `L`-function is used, and
nothing about primes follows from this alone.
-/

namespace PsiQ2
open Complex Real ArithmeticFunction

/-- `x^{1/log x} = e` for `x > 1`. -/
theorem pc_rpow_inv_log (x : ℝ) (hx : 1 < x) : x ^ (1 / Real.log x) = Real.exp 1 := by
  have hx0 : 0 < x := by linarith
  have hl : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  rw [Real.rpow_def_of_pos hx0, mul_one_div_cancel hl]

/-- The coefficient bound for `χΛ`: `|χ(n)Λ(n)| ≤ n^0 (1 + log n)^1`. -/
theorem pc_coef_le {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) (hn : 1 ≤ n) :
    ‖((fun n : ℕ => χ n) * fun n : ℕ => (Λ n : ℂ)) n‖
      ≤ 1 * (n:ℝ) ^ (0:ℝ) * (1 + Real.log n) ^ (1:ℝ) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [Pi.mul_apply, norm_mul, Real.rpow_zero, Real.rpow_one, Complex.norm_real,
    Real.norm_of_nonneg vonMangoldt_nonneg]
  have h1 := DirichletCharacter.norm_le_one χ (n : ZMod N)
  have h2 : Λ n ≤ Real.log n := vonMangoldt_le_log
  have h3 : 0 ≤ Λ n := vonMangoldt_nonneg
  calc ‖χ (n : ZMod N)‖ * Λ n ≤ 1 * Λ n := mul_le_mul_of_nonneg_right h1 h3
    _ ≤ 1 * 1 * (1 + Real.log n) := by linarith

/-- **Perron's formula for `ψ(x, χ)`** (Brief 84, WS4): GSM 203 Theorem 7.2 applied to
`f = χΛ` (`θ = 0`, `A = 1`, `C = 1`) on the line `α = 1 + 1/log x`, with `F = -L'/L` by
mathlib's `DirichletCharacter.LSeries_twist_vonMangoldt_eq`. For every Dirichlet character
`χ` of every modulus, and `x, T ≥ 2`,
`ψ(x, χ) = (1/2π) ∫_{-T}^{T} (-L'/L)(α + it, χ) x^{α+it}/(α+it) dt + O(x (log x)²/T + log x)`,
with an absolute constant `K` (`e` times the constant of `perronDirichlet` at `A = C = 1`).

Unconditional: no zero of any `L`-function is used; the integral is on `Re s > 1`, where
the series converges absolutely. -/
theorem perronPsiChi :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N : ℕ) (χ : DirichletCharacter ℂ N) (x T : ℝ), 2 ≤ x → 2 ≤ T →
      ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n * (Λ n : ℂ))
        - (∫ t in (-T)..T,
            (-deriv (LSeries fun n : ℕ => χ n) (((1 + 1 / Real.log x : ℝ) : ℂ) + t * I)
              / LSeries (fun n : ℕ => χ n) (((1 + 1 / Real.log x : ℝ) : ℂ) + t * I))
            * (x:ℂ) ^ (((1 + 1 / Real.log x : ℝ) : ℂ) + t * I)
            / (((1 + 1 / Real.log x : ℝ) : ℂ) + t * I)) / (2 * Real.pi)‖
      ≤ K * (x * Real.log x ^ 2 / T + Real.log x) := by
  obtain ⟨K0, hK0, hP⟩ := perronDirichlet 1 1 0 zero_le_one zero_le_one (by norm_num)
  refine ⟨Real.exp 1 * K0, mul_nonneg (Real.exp_pos 1).le hK0, ?_⟩
  intro N χ x T hx hT
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos hx1
  set α : ℝ := 1 + 1 / Real.log x with hαdef
  have hα1 : 1 < α := by have : 0 < 1 / Real.log x := by positivity
                         linarith
  have h := hP ((fun n : ℕ => χ n) * fun n : ℕ => (Λ n : ℂ)) (fun n hn => pc_coef_le χ n hn)
    x T α hx hT (by rw [hαdef]; linarith)
  -- the integrands agree on `Re s = α > 1`
  have hint : (∫ t in (-T)..T, LSeries ((fun n : ℕ => χ n) * fun n : ℕ => (Λ n : ℂ)) (α + t * I)
        * (x:ℂ) ^ ((α:ℂ) + t * I) / ((α:ℂ) + t * I))
      = ∫ t in (-T)..T, (-deriv (LSeries fun n : ℕ => χ n) ((α:ℂ) + t * I)
          / LSeries (fun n : ℕ => χ n) ((α:ℂ) + t * I))
          * (x:ℂ) ^ ((α:ℂ) + t * I) / ((α:ℂ) + t * I) := by
    apply intervalIntegral.integral_congr
    intro t _
    have hre : 1 < ((α:ℂ) + t * I).re := by simpa using hα1
    simp only
    rw [DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hre]
  have hsum : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((fun n : ℕ => χ n) * fun n : ℕ => (Λ n : ℂ)) n
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n * (Λ n : ℂ) := rfl
  rw [hint, hsum] at h
  refine h.trans (le_of_eq ?_)
  have hxa : x ^ α = x * Real.exp 1 := by
    rw [hαdef, Real.rpow_add hx0, Real.rpow_one, pc_rpow_inv_log x hx1]
  have hxa1 : x ^ (α - 1) = Real.exp 1 := by
    rw [show α - 1 = 1 / Real.log x by rw [hαdef]; ring, pc_rpow_inv_log x hx1]
  have h2 : Real.log x ^ ((1:ℝ) + 1) = Real.log x ^ 2 := by
    rw [show (1:ℝ) + 1 = (2:ℕ) by norm_num, Real.rpow_natCast]
  rw [hxa, hxa1, h2, Real.rpow_one]
  ring

end PsiQ2
