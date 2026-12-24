import Mathlib.Tactic.Simproc.Factors
import PsiQ2.SanityChen
import PsiQ2.SophieGermain.LowerBound.ChenCountExponent

/-!
# Sanity check on the count with factor size `X^{51/500}` (Brief 94, WS4)

At `X = 10` the size condition `r ⩾ 10^{51/500}` is automatic, since every prime is at
least `2 ⩾ 10^{51/500}`. So `chenCountExp 10 = chenCount 10 = 3`: 11, 17 and 19 are
counted, and 13 is not, since `2·13 + 1 = 27 = 3³`. Kernel-checked; assumes nothing.
-/

namespace PsiQ2.ChenCountExponent

open Finset PsiQ2.ChenCount

/-- `10^{51/500} ⩽ 2`: `10^{51/500} ⩽ 10^{1/9} ⩽ (2⁹)^{1/9} = 2`. -/
theorem sanity_rpow_exp_10_le_two : (10 : ℝ) ^ ((51 : ℝ) / 500) ≤ 2 := by
  have h1 : (10 : ℝ) ^ ((51 : ℝ) / 500) ≤ (10 : ℝ) ^ ((1 : ℝ) / 9) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h2 : (10 : ℝ) ^ ((1 : ℝ) / 9) ≤ ((2 : ℝ) ^ (9 : ℕ)) ^ ((1 : ℝ) / 9) :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
  have h3 : ((2 : ℝ) ^ (9 : ℕ)) ^ ((1 : ℝ) / 9) = 2 := by
    rw [show ((1 : ℝ) / 9) = ((9 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
  linarith

/-- **`chenCountExp 10 = 3`**. -/
theorem sanity_chenCountExp_10 : chenCountExp 10 = 3 := by
  classical
  rw [← sanity_chenCount_10]
  unfold chenCountExp chenCount
  congr 1
  apply filter_congr
  intro p _
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  · intro h
    refine ⟨h.1, h.2, fun r hr _ => ?_⟩
    have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr.two_le
    have := sanity_rpow_exp_10_le_two
    push_cast
    linarith

end PsiQ2.ChenCountExponent
