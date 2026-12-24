import PsiQ2.SanityChenExp
import PsiQ2.SophieGermain.LowerBound.ChenCountExponent2

/-!
# Sanity checks on the count with factor size `X^{103/1000}` (Brief 95, WS1)

At `X = 10` the size condition `r ⩾ 10^{103/1000}` is automatic, since every prime is at
least `2 ⩾ 10^{103/1000}`. So `chenCountExp2 10 = chenCountExp 10 = 3`: 11, 17 and 19 are
counted, and 13 is not, since `2·13 + 1 = 27 = 3³`. A second anchor checks that the
nine-piece cost leaves room in the margin: it is at most `499/50000 − 1/10000`, and it would
not be with Brief 94's uniform per-piece bound `1/300`. Kernel-checked; assumes nothing.
-/

namespace PsiQ2.ChenCountExponent2

open Finset PsiQ2.ChenCount PsiQ2.ChenCountExponent

/-- `10^{103/1000} ⩽ 2`: `10^{103/1000} ⩽ 10^{1/9} ⩽ (2⁹)^{1/9} = 2`. -/
theorem sanity_rpow_exp2_10_le_two : (10 : ℝ) ^ ((103 : ℝ) / 1000) ≤ 2 := by
  have h1 : (10 : ℝ) ^ ((103 : ℝ) / 1000) ≤ (10 : ℝ) ^ ((1 : ℝ) / 9) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h2 : (10 : ℝ) ^ ((1 : ℝ) / 9) ≤ ((2 : ℝ) ^ (9 : ℕ)) ^ ((1 : ℝ) / 9) :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
  have h3 : ((2 : ℝ) ^ (9 : ℕ)) ^ ((1 : ℝ) / 9) = 2 := by
    rw [show ((1 : ℝ) / 9) = ((9 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
  linarith

/-- **`chenCountExp2 10 = 3`**. -/
theorem sanity_chenCountExp2_10 : chenCountExp2 10 = 3 := by
  classical
  rw [← sanity_chenCountExp_10]
  unfold chenCountExp2 chenCountExp
  congr 1
  apply filter_congr
  intro p _
  have h2 := sanity_rpow_exp2_10_le_two
  have h1 := sanity_rpow_exp_10_le_two
  constructor
  · intro h
    refine ⟨h.1, h.2.1, fun r hr _ => ?_⟩
    have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr.two_le
    push_cast
    linarith
  · intro h
    refine ⟨h.1, h.2.1, fun r hr _ => ?_⟩
    have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr.two_le
    push_cast
    linarith

/-- With Brief 94's uniform per-piece bound `1/300`, nine pieces would cost more than the
room left after the `η` budget: `9·(1/3)·(1/300) > 499/50000 − 1/10000`. This is why
`log_ratio_697_le_inv` is used. -/
theorem sanity_uniform_bound_too_weak :
    (499 / 50000 : ℝ) - 1 / 10000 < 9 * (1 / 3) * (1 / 300) := by norm_num

end PsiQ2.ChenCountExponent2
