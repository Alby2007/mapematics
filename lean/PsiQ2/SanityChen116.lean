import PsiQ2.SanityChen1396
import PsiQ2.SophieGermain.LowerBound.ChenChain748

/-!
# Sanity checks on the counts with factor sizes `X^{13/94}` and `X^{7/48}` (Brief 116, WS3)

At `X = 10` the size condition `r ⩾ 10^{a}` is automatic for `a ⩽ 1/6`: every prime is at least
`2`, and `10^{1/6} ⩽ 2` since `10 ⩽ 2⁶`. Both `13/94` and `7/48` are at most `1/6`. So the explicit
filters of `chenCount1394_lower` and `chenCount748_lower` at `X = 10` have `3` elements, as
`chenCount8 10` does: 11, 17 and 19 are counted, and 13 is not, since `2·13 + 1 = 27 = 3³`.
Kernel-checked (`rw`, `filter_congr`; no compiled evaluation); assumes nothing. The values are
those of the earlier counts, since at `X = 10` the larger exponent changes nothing.
-/

namespace PsiQ2.SanityChen116

open Finset PsiQ2.ChenCount8

/-- `10^{a} ⩽ 2` for `a ⩽ 1/6`: `10^{a} ⩽ 10^{1/6} ⩽ (2⁶)^{1/6} = 2`. -/
theorem sanity_rpow_10_le_two {a : ℝ} (ha : a ≤ 1 / 6) : (10 : ℝ) ^ a ≤ 2 := by
  have h1 : (10 : ℝ) ^ a ≤ (10 : ℝ) ^ ((1 : ℝ) / 6) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) ha
  have h2 : (10 : ℝ) ^ ((1 : ℝ) / 6) ≤ ((2 : ℝ) ^ (6 : ℕ)) ^ ((1 : ℝ) / 6) :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
  have h3 : ((2 : ℝ) ^ (6 : ℕ)) ^ ((1 : ℝ) / 6) = 2 := by
    rw [show ((1 : ℝ) / 6) = ((6 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
  linarith

open scoped Classical in
/-- At `X = 10`, a size condition `10^a ⩽ r` with `a ⩽ 1/6` is automatic, so the filter is
`chenCount8`'s. -/
theorem sanity_filter_eq {a : ℝ} (ha : a ≤ 1 / 6) :
    ((Finset.Ioc 10 (2 * 10)).filter fun p => p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
      ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → ((10 : ℕ) : ℝ) ^ a ≤ r).card = 3 := by
  rw [← sanity_chenCount8_10]
  unfold chenCount8
  congr 1
  apply filter_congr
  intro p _
  have h := sanity_rpow_10_le_two ha
  have h8 := sanity_rpow8_10_le_two
  constructor
  · intro hp
    refine ⟨hp.1, hp.2.1, fun r hr _ => ?_⟩
    have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr.two_le
    push_cast
    linarith
  · intro hp
    refine ⟨hp.1, hp.2.1, fun r hr _ => ?_⟩
    have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr.two_le
    push_cast
    linarith

/-- **`chenCount1394 10 = 3`**. -/
theorem sanity_chenCount1394_10 : PsiQ2.ChenCount1394.chenCount1394 10 = 3 := by
  rw [PsiQ2.ChenCount1394.chenCount1394_eq]
  exact sanity_filter_eq (by norm_num)

/-- **`chenCount748 10 = 3`**. -/
theorem sanity_chenCount748_10 : PsiQ2.ChenCount748.chenCount748 10 = 3 := by
  rw [PsiQ2.ChenCount748.chenCount748_eq]
  exact sanity_filter_eq (by norm_num)

end PsiQ2.SanityChen116
