import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic

/-!
# Farey spacing on the circle

The pure-arithmetic spacing fact at the heart of the large sieve: distinct
Farey fractions of order `Q` are circularly separated by at least `1/Q²`.
The wraparound case is handled explicitly through the same integrality
argument — the complement numerator `q q' − |h q' − h' q|` is a positive
integer exactly as the direct numerator is.

**This module is infrastructure**: zero arithmetic content in the number-
theoretic sense — it is the arithmetic of integer cross-products, not a
statement about primes or distribution. See `docs/sg_large_sieve.md` §4.2
item 1 for the fixed statement shape.
-/

namespace PsiQ2

/-- The circular distance for points of the unit interval: the smaller of
the linear distance and its wraparound complement. -/
noncomputable def circDist01 (x y : ℝ) : ℝ := min |x - y| (1 - |x - y|)

/-- The cross-difference cast identity: the linear distance of two Farey
fractions is the integer cross-distance divided by the product of the
denominators. Private engine of both spacing lemmas. -/
private theorem farey_dist_cast {q q' h h' : ℕ} (hq : 1 ≤ q) (hq' : 1 ≤ q') :
    |(h : ℝ) / q - (h' : ℝ) / q'| =
      (|(h : ℤ) * q' - (h' : ℤ) * q| : ℝ) / ((q : ℝ) * q') := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hq'pos : (0 : ℝ) < q' := by exact_mod_cast hq'
  have h1 : (h : ℝ) / q - (h' : ℝ) / q' =
      ((h : ℝ) * q' - (h' : ℝ) * q) / (q * q') := by
    field_simp
  rw [h1, abs_div]
  have h2 : (|(q : ℝ) * q'| : ℝ) = (q : ℝ) * q' :=
    abs_of_nonneg (le_of_lt (mul_pos hqpos hq'pos))
  rw [h2]
  congr 1

/-- The integer cross-difference is nonzero exactly when the fractions
differ. -/
private theorem farey_num_ne_zero {q q' h h' : ℕ}
    (hne : (h : ℝ) / q ≠ (h' : ℝ) / q') (hq : 1 ≤ q) (hq' : 1 ≤ q') :
    (h : ℤ) * q' - (h' : ℤ) * q ≠ 0 := by
  intro hzero
  apply hne
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hq'pos : (0 : ℝ) < q' := by exact_mod_cast hq'
  have heq : (h : ℝ) * q' = (h' : ℝ) * q := by
    have hzi : (h : ℤ) * q' = (h' : ℤ) * q := by omega
    exact_mod_cast hzi
  field_simp
  linarith

/-- The integer cross-difference is strictly less than the denominator
product — the strictness is exactly what makes the wraparound numerator
positive. -/
private theorem farey_num_lt {q q' h h' : ℕ} (hq : 1 ≤ q) (hq' : 1 ≤ q')
    (hh : h < q) (hh' : h' < q') :
    |(h : ℤ) * q' - (h' : ℤ) * q| < (q : ℤ) * q' := by
  have hh1 : (h : ℤ) < q := by exact_mod_cast hh
  have hh'1 : (h' : ℤ) < q' := by exact_mod_cast hh'
  have hq1 : (1 : ℤ) ≤ q := by exact_mod_cast hq
  have hq'1 : (1 : ℤ) ≤ q' := by exact_mod_cast hq'
  have hhnn : (0 : ℤ) ≤ (h : ℤ) := by exact_mod_cast Nat.zero_le h
  have hh'nn : (0 : ℤ) ≤ (h' : ℤ) := by exact_mod_cast Nat.zero_le h'
  have hq'nn : (0 : ℤ) ≤ (q' : ℤ) := by omega
  have hqnn : (0 : ℤ) ≤ (q : ℤ) := by omega
  have e1 : (h : ℤ) * q' ≤ (q - 1) * q' := by
    have ht : (h : ℤ) ≤ q - 1 := by omega
    nlinarith [mul_le_mul_of_nonneg_right ht hq'nn]
  have e2 : (h' : ℤ) * q ≤ (q' - 1) * q := by
    have ht : (h' : ℤ) ≤ q' - 1 := by omega
    nlinarith [mul_le_mul_of_nonneg_right ht hqnn]
  have e3 : (0 : ℤ) ≤ (h : ℤ) * q' := Int.mul_nonneg hhnn hq'nn
  have e4 : (0 : ℤ) ≤ (h' : ℤ) * q := Int.mul_nonneg hh'nn hqnn
  rw [abs_lt]
  constructor <;> nlinarith

/-- The direct spacing: distinct Farey fractions differ by at least
`1/(q q')` in linear distance. -/
theorem farey_linear_spacing {q q' h h' : ℕ} (hq : 1 ≤ q) (hq' : 1 ≤ q')
    (hne : (h : ℝ) / q ≠ (h' : ℝ) / q') :
    1 / ((q : ℝ) * q') ≤ |(h : ℝ) / q - (h' : ℝ) / q'| := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hq'pos : (0 : ℝ) < q' := by exact_mod_cast hq'
  have hqq'pos : (0 : ℝ) < (q : ℝ) * q' := mul_pos hqpos hq'pos
  rw [farey_dist_cast hq hq']
  have hzi : (1 : ℤ) ≤ |(h : ℤ) * q' - (h' : ℤ) * q| := by
    have hne' := farey_num_ne_zero hne hq hq'
    have hpos : 0 < |(h : ℤ) * q' - (h' : ℤ) * q| := abs_pos.mpr hne'
    omega
  have hzr : (1 : ℝ) ≤ (|(h : ℤ) * q' - (h' : ℤ) * q| : ℝ) := by exact_mod_cast hzi
  calc 1 / ((q : ℝ) * q') = 1 * ((q : ℝ) * q')⁻¹ := by rw [div_eq_mul_inv]
    _ ≤ (|(h : ℤ) * q' - (h' : ℤ) * q| : ℝ) * ((q : ℝ) * q')⁻¹ :=
        mul_le_mul_of_nonneg_right hzr (inv_nonneg.mpr (le_of_lt hqq'pos))
    _ = (|(h : ℤ) * q' - (h' : ℤ) * q| : ℝ) / ((q : ℝ) * q') := by
        rw [div_eq_mul_inv]

/-- The wraparound spacing: the complement `1 − |x − y|` is also at least
`1/(q q')` — the numerator `q q' − |h q' − h' q|` is a positive integer.
This is the case the classical failure mode ignores; here it is the same
argument. -/
theorem farey_wraparound_spacing {q q' h h' : ℕ} (hq : 1 ≤ q) (hq' : 1 ≤ q')
    (hh : h < q) (hh' : h' < q')
    (_hne : (h : ℝ) / q ≠ (h' : ℝ) / q') :
    1 / ((q : ℝ) * q') ≤ 1 - |(h : ℝ) / q - (h' : ℝ) / q'| := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hq'pos : (0 : ℝ) < q' := by exact_mod_cast hq'
  have hqq'pos : (0 : ℝ) < (q : ℝ) * q' := mul_pos hqpos hq'pos
  rw [farey_dist_cast hq hq']
  -- the strict integer inequality, converted
  have hzlt : |(h : ℤ) * q' - (h' : ℤ) * q| < (q : ℤ) * q' :=
    farey_num_lt hq hq' hh hh'
  have hzsum : (|(h : ℤ) * q' - (h' : ℤ) * q| : ℤ) + 1 ≤ (q : ℤ) * q' := by omega
  have hsumr : (|(h : ℤ) * q' - (h' : ℤ) * q| : ℝ) + 1 ≤ (q : ℝ) * q' := by
    exact_mod_cast hzsum
  -- the key comparison: (num + 1)/(qq') ≤ 1, then linear rearrangement
  have hcmp : ((|(h : ℤ) * q' - (h' : ℤ) * q| : ℝ) + 1) / ((q : ℝ) * q') ≤ 1 := by
    calc ((|(h : ℤ) * q' - (h' : ℤ) * q| : ℝ) + 1) / ((q : ℝ) * q')
        = ((|(h : ℤ) * q' - (h' : ℤ) * q| : ℝ) + 1) * ((q : ℝ) * q')⁻¹ := by
          rw [div_eq_mul_inv]
      _ ≤ ((q : ℝ) * q') * ((q : ℝ) * q')⁻¹ :=
          mul_le_mul_of_nonneg_right hsumr (inv_nonneg.mpr (le_of_lt hqq'pos))
      _ = 1 := mul_inv_cancel₀ (ne_of_gt hqq'pos)
  have hsplit : (|(h : ℤ) * q' - (h' : ℤ) * q| : ℝ) / ((q : ℝ) * q') +
      1 / ((q : ℝ) * q') =
      ((|(h : ℤ) * q' - (h' : ℤ) * q| : ℝ) + 1) / ((q : ℝ) * q') := by
    rw [add_div]
  linarith

/-- The packaging theorem: distinct Farey fractions of order `Q` are
circularly separated by at least `1/Q²` — both halves of the circular
distance, assembled. -/
theorem farey_circular_spacing {Q q q' h h' : ℕ} (hq : 1 ≤ q) (hq' : 1 ≤ q')
    (hQQ : q ≤ Q) (hQQ' : q' ≤ Q) (hh : h < q) (hh' : h' < q')
    (hne : (h : ℝ) / q ≠ (h' : ℝ) / q') :
    1 / ((Q : ℝ) ^ 2) ≤ circDist01 ((h : ℝ) / q) ((h' : ℝ) / q') := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hq'pos : (0 : ℝ) < q' := by exact_mod_cast hq'
  have hqq'pos : (0 : ℝ) < (q : ℝ) * q' := mul_pos hqpos hq'pos
  -- the denominator comparison q q' ≤ Q²
  have hle : (q : ℝ) * q' ≤ (Q : ℝ) ^ 2 := by
    have hz : q * q' ≤ Q ^ 2 := by
      calc q * q' ≤ Q * Q := by
            exact Nat.mul_le_mul hQQ hQQ'
        _ = Q ^ 2 := by ring
    have hzr : ((q * q' : ℕ) : ℝ) ≤ ((Q ^ 2 : ℕ) : ℝ) := by exact_mod_cast hz
    push_cast at hzr ⊢
    exact hzr
  -- reciprocal monotonicity: 1/Q² ≤ 1/(qq')
  have hrec : 1 / ((Q : ℝ) ^ 2) ≤ 1 / ((q : ℝ) * q') := by
    have hQ2pos : (0 : ℝ) < (Q : ℝ) ^ 2 := by
      have : (0 : ℝ) < q := hqpos
      have hQ : (0 : ℝ) < Q := by
        have : (1 : ℝ) ≤ q := by exact_mod_cast hq
        have hqQ : (q : ℝ) ≤ Q := by exact_mod_cast hQQ
        linarith
      positivity
    calc 1 / ((Q : ℝ) ^ 2) = 1 * ((Q : ℝ) ^ 2)⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ 1 * ((q : ℝ) * q')⁻¹ := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact inv_anti₀ hqq'pos hle
      _ = 1 / ((q : ℝ) * q') := by rw [div_eq_mul_inv]
  -- both halves of the circular distance
  have hlin := farey_linear_spacing hq hq' hne
  have hwrap := farey_wraparound_spacing hq hq' hh hh' hne
  unfold circDist01
  rw [le_min_iff]
  exact ⟨le_trans hrec hlin, le_trans hrec hwrap⟩

end PsiQ2
