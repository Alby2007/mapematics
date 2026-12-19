import Mathlib.NumberTheory.Chebyshev

/-!
# Prime reciprocal partial summation

This file contains the exact Abel-summation identity for sums of reciprocals of
primes.  It is preparatory unconditional infrastructure for Mertens-type
estimates; no asymptotic or bounded-error Mertens theorem is asserted here.
-/

noncomputable section

open Nat hiding log
open Finset Real
open scoped Nat.Prime

namespace PsiQ2

/-- The finite sum of prime reciprocals up to the real endpoint `x`. -/
noncomputable def primeReciprocalSum (x : ℝ) : ℝ :=
  ∑ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 : ℝ) / p

/-- Abel summation for the prime reciprocal sum. -/
theorem primeReciprocalSum_eq_pi_div_add_integral {x : ℝ} (hx : 2 ≤ x) :
    primeReciprocalSum x =
      (π ⌊x⌋₊ : ℝ) / x + ∫ t in 2..x, (π ⌊t⌋₊ : ℝ) / t ^ 2 := by
  unfold primeReciprocalSum
  rw [sum_filter]
  let a : ℕ → ℝ := Set.indicator (Set.ofPred Nat.Prime) (fun n ↦ 1)
  trans ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, (n : ℝ)⁻¹ * a n
  · refine sum_congr rfl fun n hn ↦ ?_
    split_ifs with h
    · simp [a, h, div_eq_mul_inv]
    · simp [a, h]
  rw [sum_mul_eq_sub_integral_mul₁ a (f := fun n ↦ (n : ℝ)⁻¹)
    (by simp [a, not_prime_zero]) (by simp [a, not_prime_one]) _ (fun z ⟨hz, _⟩ ↦ (by fun_prop (disch := linarith))) ?hint,
    ← intervalIntegral.integral_of_le hx]
  case hint =>
    refine ContinuousOn.integrableOn_Icc fun z ⟨hz, _⟩ ↦ ContinuousWithinAt.congr ?_
      (fun _ _ ↦ deriv_inv) deriv_inv
    have : z ≠ 0 := by linarith
    exact ContinuousAt.continuousWithinAt <| ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 this)).neg
  simp only [primeCounting, primeCounting', count_eq_card_filter_range]
  have int_deriv (f : ℝ → ℝ) :
      ∫ u in 2..x, deriv (fun x : ℝ ↦ x⁻¹) u * f u =
      ∫ u in 2..x, -(f u / u ^ 2) := by
    apply intervalIntegral.integral_congr
    intro u hu
    simp [deriv_inv, field]
  rw [int_deriv]
  simp [a, Set.indicator_apply, range_succ_eq_Icc_zero, intervalIntegral.integral_neg]
  ring_nf

end PsiQ2
