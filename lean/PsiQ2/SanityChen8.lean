import PsiQ2.SanityChenExp2
import PsiQ2.SophieGermain.LowerBound.ChenCount8

/-!
# Sanity checks on the count with factor size `X^{1/8}` (Brief 100, WS5)

At `X = 10` the size condition `r ⩾ 10^{1/8}` is automatic, since every prime is at least
`2 ⩾ 10^{1/8}` (`10 ⩽ 2⁸`). So the explicit filter of `chenCount8_lower` at `X = 10` has
`3` elements, as `chenCountExp2 10` does: 11, 17 and 19 are counted, and 13 is not, since
`2·13 + 1 = 27 = 3³`. Kernel-checked; assumes nothing.
-/

namespace PsiQ2.ChenCount8

open Finset PsiQ2.ChenCount PsiQ2.ChenCountExponent PsiQ2.ChenCountExponent2

/-- `10^{1/8} ⩽ 2`: `10^{1/8} ⩽ (2⁸)^{1/8} = 2`. -/
theorem sanity_rpow8_10_le_two : (10 : ℝ) ^ ((1 : ℝ) / 8) ≤ 2 := by
  have h2 : (10 : ℝ) ^ ((1 : ℝ) / 8) ≤ ((2 : ℝ) ^ (8 : ℕ)) ^ ((1 : ℝ) / 8) :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
  have h3 : ((2 : ℝ) ^ (8 : ℕ)) ^ ((1 : ℝ) / 8) = 2 := by
    rw [show ((1 : ℝ) / 8) = ((8 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
  linarith

/-- **`chenCount8 10 = 3`**. -/
theorem sanity_chenCount8_10 : chenCount8 10 = 3 := by
  classical
  rw [← sanity_chenCountExp2_10]
  unfold chenCount8 chenCountExp2
  congr 1
  apply filter_congr
  intro p _
  have h8 := sanity_rpow8_10_le_two
  have h2 := sanity_rpow_exp2_10_le_two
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

open scoped Classical in
/-- **The explicit filter of `chenCount8_lower` at `X = 10` has three elements.** -/
theorem sanity_chenCount8_explicit_10 :
    ((Finset.Ioc 10 (2 * 10)).filter fun p => p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
      ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → ((10 : ℕ) : ℝ) ^ ((1 : ℝ) / 8) ≤ r).card = 3 := by
  rw [← chenCount8_eq]
  exact sanity_chenCount8_10

end PsiQ2.ChenCount8
