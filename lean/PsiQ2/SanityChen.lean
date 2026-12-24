import Mathlib.Tactic.Simproc.Factors
import PsiQ2.SophieGermain.LowerBound.ChenCount

/-!
# Sanity checks on the Chen counting functions (Brief 93, WS3)

Small closed instances that pin what `chenCount` and `chenCountRough` mean: the window is
`(X, 2X]`, with the lower end excluded and the upper end included, and `Ω(2p + 1) ⩽ 2` counts
prime factors with multiplicity. The primes in `(10, 20]` are 11, 13, 17 and 19, and
`2p + 1` is 23, 27 = 3³, 35 and 39. So 13 is excluded, and three are counted. These checks
use `norm_num`, `simp` and `decide` (no `native_decide`) and assume nothing.
-/

namespace PsiQ2.ChenCount

open Finset

/-- The counted set at `X = 10` is `{11, 17, 19}`. -/
theorem sanity_chenCount_set_10 :
    ((Finset.Ioc 10 (2 * 10)).filter fun p => p.Prime ∧ IsAlmostPrime 2 (2 * p + 1)) =
      {11, 17, 19} := by
  ext p
  simp only [mem_filter, mem_Ioc, mem_insert, mem_singleton]
  constructor
  · rintro ⟨⟨h1, h2⟩, hp, ha⟩
    interval_cases p <;> first
      | (left; rfl) | (right; left; rfl) | (right; right; rfl)
      | (exfalso; simp [IsAlmostPrime, Nat.primeFactorsList_ofNat] at ha; done)
      | (exfalso; norm_num at hp)
  · rintro (rfl | rfl | rfl) <;>
      exact ⟨by norm_num, by norm_num, by simp [IsAlmostPrime, Nat.primeFactorsList_ofNat]⟩

/-- **`chenCount 10 = 3`**: 11, 17 and 19 are counted, and 13 is not (`27 = 3³`). -/
theorem sanity_chenCount_10 : chenCount 10 = 3 := by
  unfold chenCount
  rw [sanity_chenCount_set_10]
  rfl

/-- `10^{1/10} ⩽ 2`, since `10 ⩽ 2^{10}`. -/
theorem sanity_rpow_tenth_10_le_two : (10 : ℝ) ^ ((1 : ℝ) / 10) ≤ 2 := by
  have h : (10 : ℝ) ^ ((1 : ℝ) / 10) ≤ ((2 : ℝ) ^ (10 : ℕ)) ^ ((1 : ℝ) / 10) :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
  have h2 : ((2 : ℝ) ^ (10 : ℕ)) ^ ((1 : ℝ) / 10) = 2 := by
    rw [show ((1 : ℝ) / 10) = ((10 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
  linarith

/-- **`chenCountRough 10 = 3`**: at `X = 10` the size condition is automatic, since every
prime is at least `2 ⩾ 10^{1/10}`. -/
theorem sanity_chenCountRough_10 : chenCountRough 10 = 3 := by
  classical
  rw [← sanity_chenCount_10]
  unfold chenCountRough chenCount
  congr 1
  apply filter_congr
  intro p _
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  · intro h
    refine ⟨h.1, h.2, fun r hr _ => ?_⟩
    have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr.two_le
    have := sanity_rpow_tenth_10_le_two
    push_cast
    linarith

end PsiQ2.ChenCount
