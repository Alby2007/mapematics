import PsiQ2.SophieGermain.RefinedInterval42
import PsiQ2.SophieGermain.RefinedTail
import PsiQ2.SophieGermain.AllX
import Mathlib.Tactic

/-!
# The family-denominator large-range tail (Brief 42, Step 4)

The `2^160` tail re-derived with the family closed form of
`FamilyClosedForm.lean`.  Because the family bound has a **positive** linear
term (`famC1 > 0`), the quadratic-only consequence uses the coefficient
`1/3` exactly (Brief 40 needed `13/40` to absorb the negative linear term):
`famC1·u − u/9 ≥ 0` already dominates the correction since `28·2^{-k} ≤ 1`
for `k ≥ 5`.  The main coefficient is then `(29/10)²/(1/3) ≤ 26` and the total
`26 + 1 + 1 = 28`.  The divisor error is the refined polynomial one; since
`sgRemPoly6 u ≤ (u + 1)⁵` termwise for `u ≥ 0`, the existing crude-error
analysis applies verbatim.  Parallel to `piSG_le_28_of_two_pow160_le`;
nothing here replaces the original declarations.  Upper bounds only.
-/

namespace PsiQ2

/-- The quadratic-only consequence of the family closed-form denominator bound
at the `2^160` dyadic setup, with coefficient `1/3` exactly: the positive
linear term more than covers the exponentially small floor correction. -/
theorem sg160_family_denominator_ge_third_log_sq (x : ℕ) (hx : 2 ^ 160 ≤ x) :
    (1 / 3 : ℝ) *
        Real.log ((2 ^ ((57 * Nat.log 2 x) / 160) : ℕ) : ℝ) ^ 2 ≤
      truncatedSelbergDenominator
        (sgBoundingSieve x (2 ^ ((57 * Nat.log 2 x) / 160)))
        (2 ^ ((57 * Nat.log 2 x) / 160)) := by
  let L : ℕ := Nat.log 2 x
  let k : ℕ := (57 * L) / 160
  have hx0 : x ≠ 0 := by omega
  have hL : 160 ≤ L := by
    dsimp [L]
    exact (Nat.le_log_iff_pow_le Nat.one_lt_two hx0).mpr hx
  have hk57 : 57 ≤ k := by omega
  have hk7 : 7 ≤ k := by omega
  have hbase := truncatedSelbergDenominator_ge_family_closed x (2 ^ k) k le_rfl hk7
  rw [log_two_pow_nat] at hbase
  change (1 / 3 : ℝ) * Real.log ((2 ^ k : ℕ) : ℝ) ^ 2 ≤
    truncatedSelbergDenominator (sgBoundingSieve x (2 ^ k)) (2 ^ k)
  rw [log_two_pow_nat]
  set u : ℝ := (k : ℝ) * Real.log 2 with hu
  have hf1l := famC1_gt
  have hf0l := famC0_gt
  have hcopu := cop6lin_lt
  have hcoppos := cop6lin_pos
  have htlo := Real.log_two_gt_d9
  have htpos : 0 < Real.log 2 := by
    norm_num at htlo ⊢
    linarith
  have hkreal : (57 : ℝ) ≤ k := by exact_mod_cast hk57
  have huunn : 0 ≤ u := by positivity
  have hcorrsmall : 28 * (1 / 2 : ℝ) ^ k ≤ 1 := by
    have h1 : (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ 5 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 5 ≤ k)
    norm_num at h1 ⊢
    linarith
  have hfacnn : 0 ≤ u / 9 + cop6lin := by positivity
  have hcorrle : famCorr k ≤ u / 9 + cop6lin := by
    unfold famCorr
    have h1 : 28 * (1 / 2 : ℝ) ^ k * (u / 9 + cop6lin) ≤ 1 * (u / 9 + cop6lin) :=
      mul_le_mul_of_nonneg_right hcorrsmall hfacnn
    linarith
  have hnonneg : 0 ≤ famC1 * u + famC0 - famCorr k := by
    have h1 : famC1 * u + famC0 - famCorr k ≥ famC1 * u + famC0 - (u / 9 + cop6lin) := by
      linarith
    have h2 : famC1 * u + famC0 - (u / 9 + cop6lin) =
        (famC1 - 1 / 9) * u + (famC0 - cop6lin) := by ring
    rw [h2] at h1
    have hcoef : (1.1322 - 1 / 9 : ℝ) ≤ famC1 - 1 / 9 := by linarith
    have hconnn : (0 : ℝ) ≤ famC0 - cop6lin := by linarith
    have hterm : (1.1322 - 1 / 9 : ℝ) * u ≤ (famC1 - 1 / 9) * u :=
      mul_le_mul_of_nonneg_right hcoef huunn
    have hposcoef : (0 : ℝ) < 1.1322 - 1 / 9 := by norm_num
    nlinarith [h1, hterm, hconnn, huunn]
  have huquad : (1 / 3 : ℝ) * u ^ 2 ≤ u ^ 2 / 3 + famC1 * u + famC0 - famCorr k := by
    nlinarith [hnonneg, huunn]
  exact huquad.trans hbase

/-- The `2^160` instance with the family denominator and the refined
polynomial remainder: constant 28 with coefficient exactly `1/3`.  Parallel to
`piSG_le_28_of_two_pow160_le`, which is unchanged. -/
theorem piSG_le_28_of_two_pow160_le_family {x : ℕ} (hx : 2 ^ 160 ≤ x) :
    (piSG x : ℝ) ≤ 28 * (x : ℝ) / (Real.log x) ^ 2 := by
  let L : ℕ := Nat.log 2 x
  let k : ℕ := (57 * L) / 160
  have hx0 : x ≠ 0 := by omega
  have hL : 160 ≤ L := by
    dsimp [L]
    exact (Nat.le_log_iff_pow_le Nat.one_lt_two hx0).mpr hx
  have hk1 : 1 ≤ k := by omega
  have hx1 : 1 < x := by omega
  have hD := sg160_family_denominator_ge_third_log_sq x hx
  have hpack := piSG_le_of_denominator_bound_refined x (2 ^ k) k hk1 le_rfl
    (by norm_num : (0 : ℝ) < 1 / 3) hD
  have hratio := sg160_log_ratio_le_29_10 hx
  have hmain0 := one_div_mul_main_le_of_log_ratio x k hk1 hx1
    (by norm_num : (0 : ℝ) < 1 / 3)
    (by norm_num : (0 : ℝ) ≤ 29 / 10) hratio
  have hmaincoef : ((29 / 10 : ℝ) ^ 2 / (1 / 3 : ℝ)) ≤ 26 := by
    norm_num
  have hxnonneg : 0 ≤ (x : ℝ) := by positivity
  have hlogxnonneg : 0 ≤ (Real.log x) ^ 2 := by positivity
  have hmaincoefx := mul_le_mul_of_nonneg_right hmaincoef hxnonneg
  have hmainupper := div_le_div_of_nonneg_right hmaincoefx hlogxnonneg
  have hmain := hmain0.trans hmainupper
  have herrcrude := sg160_error_le_one x hx
  change ((((2 ^ k) ^ 2 : ℕ) : ℝ)) *
      (2 * Real.log ((2 ^ k : ℕ) : ℝ) + 1) ^ 5 ≤
    (1 : ℝ) * (x : ℝ) / (Real.log x) ^ 2 at herrcrude
  have hpolydom : sgRemPoly6 (2 * Real.log ((2 ^ k : ℕ) : ℝ)) ≤
      (2 * Real.log ((2 ^ k : ℕ) : ℝ) + 1) ^ 5 :=
    sgRemPoly6_le_one_add_pow5 (by positivity)
  have hR2nn : (0 : ℝ) ≤ (((2 ^ k) ^ 2 : ℕ) : ℝ) := by positivity
  have herrscale : ((((2 ^ k) ^ 2 : ℕ) : ℝ)) *
        sgRemPoly6 (2 * Real.log ((2 ^ k : ℕ) : ℝ)) ≤
      ((((2 ^ k) ^ 2 : ℕ) : ℝ)) *
        (2 * Real.log ((2 ^ k : ℕ) : ℝ) + 1) ^ 5 :=
    mul_le_mul_of_nonneg_left hpolydom hR2nn
  have herr : ((((2 ^ k) ^ 2 : ℕ) : ℝ)) *
        sgRemPoly6 (2 * Real.log ((2 ^ k : ℕ) : ℝ)) ≤
      (1 : ℝ) * (x : ℝ) / (Real.log x) ^ 2 :=
    herrscale.trans herrcrude
  have hheight0 := dyadic_height_le_error_term k hk1
  have hheight : ((2 ^ k : ℕ) : ℝ) + 1 ≤
      (1 : ℝ) * (x : ℝ) / (Real.log x) ^ 2 := hheight0.trans herrcrude
  let S : ℝ := (x : ℝ) / (Real.log x) ^ 2
  have hmain' : 1 / (1 / 3 : ℝ) * (x : ℝ) /
        Real.log ((2 ^ k : ℕ) : ℝ) ^ 2 ≤ (26 : ℝ) * S := by
    dsimp [S]
    convert hmain using 1 <;> ring
  have herr' : ((((2 ^ k) ^ 2 : ℕ) : ℝ)) *
        sgRemPoly6 (2 * Real.log ((2 ^ k : ℕ) : ℝ)) ≤ (1 : ℝ) * S := by
    dsimp [S]
    convert herr using 1 <;> ring
  have hheight' : ((2 ^ k : ℕ) : ℝ) + 1 ≤ (1 : ℝ) * S := by
    dsimp [S]
    convert hheight using 1 <;> ring
  have hxposreal : 0 < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hlogxpos : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx1)
  have hSpos : 0 < S := by
    dsimp [S]
    exact div_pos hxposreal (pow_pos hlogxpos 2)
  have ht : (piSG x : ℝ) ≤ 28 * S := by nlinarith [hSpos]
  dsimp [S] at ht
  convert ht using 1 <;> ring

/-- Numeric instance: the family-denominator constant for `(k, a, b) = (32, 99, 100)`,
target numeral 28 (Brief 42 large-range cover, piece interval inside `[2^99, 2^160)`). -/
theorem fixedIntervalConst42_32_99_100_le_28 :
    fixedDyadicIntervalConstant42Upper 32 99 100
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (28 : ℝ) := by
  norm_num [fixedDyadicIntervalConstant42Upper, sgRemPoly6]

/-- Numeric instance: the family-denominator constant for `(k, a, b) = (33, 100, 102)`,
target numeral 28 (Brief 42 large-range cover, piece interval inside `[2^99, 2^160)`). -/
theorem fixedIntervalConst42_33_100_102_le_28 :
    fixedDyadicIntervalConstant42Upper 33 100 102
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (28 : ℝ) := by
  norm_num [fixedDyadicIntervalConstant42Upper, sgRemPoly6]

/-- Numeric instance: the family-denominator constant for `(k, a, b) = (34, 102, 105)`,
target numeral 28 (Brief 42 large-range cover, piece interval inside `[2^99, 2^160)`). -/
theorem fixedIntervalConst42_34_102_105_le_28 :
    fixedDyadicIntervalConstant42Upper 34 102 105
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (28 : ℝ) := by
  norm_num [fixedDyadicIntervalConstant42Upper, sgRemPoly6]

/-- Numeric instance: the family-denominator constant for `(k, a, b) = (35, 105, 108)`,
target numeral 28 (Brief 42 large-range cover, piece interval inside `[2^99, 2^160)`). -/
theorem fixedIntervalConst42_35_105_108_le_28 :
    fixedDyadicIntervalConstant42Upper 35 105 108
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (28 : ℝ) := by
  norm_num [fixedDyadicIntervalConstant42Upper, sgRemPoly6]

/-- Numeric instance: the family-denominator constant for `(k, a, b) = (37, 108, 113)`,
target numeral 28 (Brief 42 large-range cover, piece interval inside `[2^99, 2^160)`). -/
theorem fixedIntervalConst42_37_108_113_le_28 :
    fixedDyadicIntervalConstant42Upper 37 108 113
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (28 : ℝ) := by
  norm_num [fixedDyadicIntervalConstant42Upper, sgRemPoly6]

/-- Numeric instance: the family-denominator constant for `(k, a, b) = (39, 113, 120)`,
target numeral 28 (Brief 42 large-range cover, piece interval inside `[2^99, 2^160)`). -/
theorem fixedIntervalConst42_39_113_120_le_28 :
    fixedDyadicIntervalConstant42Upper 39 113 120
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (28 : ℝ) := by
  norm_num [fixedDyadicIntervalConstant42Upper, sgRemPoly6]

/-- Numeric instance: the family-denominator constant for `(k, a, b) = (42, 120, 129)`,
target numeral 28 (Brief 42 large-range cover, piece interval inside `[2^99, 2^160)`). -/
theorem fixedIntervalConst42_42_120_129_le_28 :
    fixedDyadicIntervalConstant42Upper 42 120 129
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (28 : ℝ) := by
  norm_num [fixedDyadicIntervalConstant42Upper, sgRemPoly6]

/-- Numeric instance: the family-denominator constant for `(k, a, b) = (46, 129, 142)`,
target numeral 28 (Brief 42 large-range cover, piece interval inside `[2^99, 2^160)`). -/
theorem fixedIntervalConst42_46_129_142_le_28 :
    fixedDyadicIntervalConstant42Upper 46 129 142
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (28 : ℝ) := by
  norm_num [fixedDyadicIntervalConstant42Upper, sgRemPoly6]

/-- Numeric instance: the family-denominator constant for `(k, a, b) = (52, 142, 160)`,
target numeral 28 (Brief 42 large-range cover, piece interval inside `[2^99, 2^160)`). -/
theorem fixedIntervalConst42_52_142_160_le_28 :
    fixedDyadicIntervalConstant42Upper 52 142 160
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (28 : ℝ) := by
  norm_num [fixedDyadicIntervalConstant42Upper, sgRemPoly6]

/-- The large-range endpoint with constant 28 from `2^99`: family-denominator
fixed pieces inside `[2^99, 2^160)` (worst `(46; 129, 142)` at ≈ 26.7 by the
surrogate, all below 28) and the family `2^160` tail at 28.  Parallel to
`piSG_le_30_of_two_pow99_le`, which is unchanged. -/
theorem piSG_le_28_of_two_pow99_le {x : ℕ} (hx : 2 ^ 99 ≤ x) :
    (piSG x : ℝ) ≤ 28 * (x : ℝ) / (Real.log x) ^ 2 := by

  rcases lt_or_ge x (2 ^ 100) with h1 | h1
  · exact piSG_le_of_interval_numeric_42 x 32 99 100
      (by norm_num) (by norm_num) (by norm_num) hx h1
      fixedIntervalConst42_32_99_100_le_28

  rcases lt_or_ge x (2 ^ 102) with h2 | h2
  · exact piSG_le_of_interval_numeric_42 x 33 100 102
      (by norm_num) (by norm_num) (by norm_num) h1 h2
      fixedIntervalConst42_33_100_102_le_28

  rcases lt_or_ge x (2 ^ 105) with h3 | h3
  · exact piSG_le_of_interval_numeric_42 x 34 102 105
      (by norm_num) (by norm_num) (by norm_num) h2 h3
      fixedIntervalConst42_34_102_105_le_28

  rcases lt_or_ge x (2 ^ 108) with h4 | h4
  · exact piSG_le_of_interval_numeric_42 x 35 105 108
      (by norm_num) (by norm_num) (by norm_num) h3 h4
      fixedIntervalConst42_35_105_108_le_28

  rcases lt_or_ge x (2 ^ 113) with h5 | h5
  · exact piSG_le_of_interval_numeric_42 x 37 108 113
      (by norm_num) (by norm_num) (by norm_num) h4 h5
      fixedIntervalConst42_37_108_113_le_28

  rcases lt_or_ge x (2 ^ 120) with h6 | h6
  · exact piSG_le_of_interval_numeric_42 x 39 113 120
      (by norm_num) (by norm_num) (by norm_num) h5 h6
      fixedIntervalConst42_39_113_120_le_28

  rcases lt_or_ge x (2 ^ 129) with h7 | h7
  · exact piSG_le_of_interval_numeric_42 x 42 120 129
      (by norm_num) (by norm_num) (by norm_num) h6 h7
      fixedIntervalConst42_42_120_129_le_28

  rcases lt_or_ge x (2 ^ 142) with h8 | h8
  · exact piSG_le_of_interval_numeric_42 x 46 129 142
      (by norm_num) (by norm_num) (by norm_num) h7 h8
      fixedIntervalConst42_46_129_142_le_28

  rcases lt_or_ge x (2 ^ 160) with h9 | h9
  · exact piSG_le_of_interval_numeric_42 x 52 142 160
      (by norm_num) (by norm_num) (by norm_num) h8 h9
      fixedIntervalConst42_52_142_160_le_28

  exact piSG_le_28_of_two_pow160_le_family h9

end PsiQ2
