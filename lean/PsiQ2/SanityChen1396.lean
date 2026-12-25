import PsiQ2.SanityChen8
import PsiQ2.SophieGermain.LowerBound.ChenChain1396

/-!
# Sanity checks on the count with factor size `X^{13/96}` (Brief 102, WS5)

At `X = 10` the size condition `r ⩾ 10^{13/96}` is automatic, since every prime is at least
`2 ⩾ 10^{1/7} ⩾ 10^{13/96}` (`10 ⩽ 2⁷` and `13/96 ⩽ 1/7`). So the explicit filter of
`chenCount1396_lower` at `X = 10` has `3` elements, as `chenCount8 10` does: 11, 17 and 19
are counted, and 13 is not, since `2·13 + 1 = 27 = 3³`. Kernel-checked; assumes nothing.
-/

namespace PsiQ2.ChenCount1396

open Finset PsiQ2.ChenCount8

/-- `10^{13/96} ⩽ 2`: `10^{13/96} ⩽ 10^{1/7} ⩽ (2⁷)^{1/7} = 2`. -/
theorem sanity_rpow1396_10_le_two : (10 : ℝ) ^ ((13 : ℝ) / 96) ≤ 2 := by
  have h1 : (10 : ℝ) ^ ((13 : ℝ) / 96) ≤ (10 : ℝ) ^ ((1 : ℝ) / 7) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h2 : (10 : ℝ) ^ ((1 : ℝ) / 7) ≤ ((2 : ℝ) ^ (7 : ℕ)) ^ ((1 : ℝ) / 7) :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
  have h3 : ((2 : ℝ) ^ (7 : ℕ)) ^ ((1 : ℝ) / 7) = 2 := by
    rw [show ((1 : ℝ) / 7) = ((7 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
  linarith

/-- **`chenCount1396 10 = 3`**. -/
theorem sanity_chenCount1396_10 : chenCount1396 10 = 3 := by
  classical
  rw [← sanity_chenCount8_10]
  unfold chenCount1396 chenCount8
  congr 1
  apply filter_congr
  intro p _
  have h96 := sanity_rpow1396_10_le_two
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
/-- **The explicit filter of `chenCount1396_lower` at `X = 10` has three elements.** -/
theorem sanity_chenCount1396_explicit_10 :
    ((Finset.Ioc 10 (2 * 10)).filter fun p => p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
      ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → ((10 : ℕ) : ℝ) ^ ((13 : ℝ) / 96) ≤ r).card = 3 := by
  rw [← chenCount1396_eq]
  exact sanity_chenCount1396_10

end PsiQ2.ChenCount1396
