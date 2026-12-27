import PsiQ2.SanityChen1396
import PsiQ2.SophieGermain.LowerBound.ChenCount311

/-!
# Sanity checks on the count with factor size `X^{3/11}` (Brief 110, WS4)

At `X = 10` the size condition `r ⩾ 10^{3/11}` is automatic, since every prime is at least
`2 ⩾ 10^{3/11}` (`10³ = 1000 ⩽ 2048 = 2¹¹`). So the explicit filter of `chenCount311_lower_of`
at `X = 10` has `3` elements, as `chenCount8 10` does: 11, 17 and 19 are counted, and 13 is
not, since `2·13 + 1 = 27 = 3³`. Kernel-checked; assumes nothing (this is a count at one
value of `X`, not a statement about `H`).
-/

namespace PsiQ2.ChenCount311

open Finset PsiQ2.ChenCount8 PsiQ2.ChenCount1396

/-- `10^{3/11} ⩽ 2`: `10^{3/11} = (10³)^{1/11} ⩽ (2¹¹)^{1/11} = 2`. -/
theorem sanity_rpow311_10_le_two : (10 : ℝ) ^ ((3 : ℝ) / 11) ≤ 2 := by
  have h1 : (10 : ℝ) ^ ((3 : ℝ) / 11) = ((10 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 11) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h2 : ((10 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 11) ≤ ((2 : ℝ) ^ (11 : ℕ)) ^ ((1 : ℝ) / 11) :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
  have h3 : ((2 : ℝ) ^ (11 : ℕ)) ^ ((1 : ℝ) / 11) = 2 := by
    rw [show ((1 : ℝ) / 11) = ((11 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
  linarith

/-- **`chenCount311 10 = 3`**. -/
theorem sanity_chenCount311_10 : chenCount311 10 = 3 := by
  classical
  rw [← sanity_chenCount8_10]
  unfold chenCount311 chenCount8
  congr 1
  apply filter_congr
  intro p _
  have h311 := sanity_rpow311_10_le_two
  have h8 := sanity_rpow8_10_le_two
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
/-- **The explicit filter of `chenCount311_lower_of` at `X = 10` has three elements.** -/
theorem sanity_chenCount311_explicit_10 :
    ((Finset.Ioc 10 (2 * 10)).filter fun p => p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
      ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → ((10 : ℕ) : ℝ) ^ ((3 : ℝ) / 11) ≤ r).card = 3 := by
  rw [← chenCount311_eq]
  exact sanity_chenCount311_10

end PsiQ2.ChenCount311
