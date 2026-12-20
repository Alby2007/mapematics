import PsiQ2.SophieGermain.RefinedInterval40
import PsiQ2.SophieGermain.AllX
import Mathlib.Tactic

/-!
# The refined large-range tail (Brief 40, Step 3)

The `2^160` tail re-derived with the refined denominator bound
`truncatedSelbergDenominator_ge_refined` (leading coefficient `1/3`).  Because
the refined bound has a negative linear term, the quadratic-only consequence
uses `a = 13/40`, slightly below `1/3`.  The main coefficient is then
`(29/10)²/(13/40) ≤ 26` and the total `26 + 1 + 1 = 28`.  The divisor error is
the refined polynomial one; since `sgRemPoly6 u ≤ (u + 1)⁵` termwise for
`u ≥ 0`, the existing crude-error analysis applies verbatim.  Parallel to
`piSG_le_40_of_two_pow160_le`; nothing here replaces the original
declarations.  Upper bounds only.
-/

namespace PsiQ2

/-- The refined error polynomial is termwise dominated by `(u + 1)⁵` for
`u ≥ 0`: `u⁵/120 ≤ u⁵`, `5u⁴/24 ≤ 5u⁴`, `5u³/3 ≤ 10u³`, `5u² ≤ 10u²`. -/
theorem sgRemPoly6_le_one_add_pow5 {u : ℝ} (hu : 0 ≤ u) :
    sgRemPoly6 u ≤ (u + 1) ^ 5 := by
  have h0 : (u + 1) ^ 5 = u ^ 5 + 5 * u ^ 4 + 10 * u ^ 3 + 10 * u ^ 2 + 5 * u + 1 := by
    ring
  unfold sgRemPoly6
  rw [h0]
  nlinarith [pow_nonneg hu 5, pow_nonneg hu 4, pow_nonneg hu 3, pow_nonneg hu 2]

/-- The quadratic-only consequence of the refined denominator bound at the
`2^160` dyadic setup, with coefficient `13/40`, slightly below `1/3`.  The
negative linear term is absorbed because `k log 2 ≥ 57 log 2` is large. -/
theorem sg160_refined_denominator_ge_13_40_log_sq (x : ℕ) (hx : 2 ^ 160 ≤ x) :
    (13 / 40 : ℝ) *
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
  have hk2 : 2 ≤ k := by omega
  have hbase := truncatedSelbergDenominator_ge_refined x (2 ^ k) k le_rfl hk2
  rw [log_two_pow_nat] at hbase
  have htlo := Real.log_two_gt_d9
  have htpos : 0 < Real.log 2 := by
    norm_num at htlo ⊢
    linarith
  have hkreal : (57 : ℝ) ≤ k := by exact_mod_cast hk57
  have hktlarge : (57 : ℝ) * Real.log 2 ≤ (k : ℝ) * Real.log 2 := by
    have h := mul_le_mul_of_nonneg_right hkreal htpos.le
    calc
      (57 : ℝ) * Real.log 2 ≤ (k : ℝ) * Real.log 2 := by
        have h2 := mul_le_mul_of_nonneg_right hkreal htpos.le
        nlinarith
      _ = (k : ℝ) * Real.log 2 := rfl
  have hf1l := strip2f1_gt
  have hf0l := strip2f0_gt
  have hklo : (39.5 : ℝ) ≤ (k : ℝ) * Real.log 2 := by
    norm_num at htlo ⊢
    nlinarith [hktlarge]
  have hcorr : 4 * (1 / 2 : ℝ) ^ k ≤ (0.0000000001 : ℝ) := by
    have h1 : (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ 57 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk57
    norm_num at h1 ⊢
    linarith
  have hf1term : (-0.2160 : ℝ) * ((k : ℝ) * Real.log 2) ≤
      strip2f1 * ((k : ℝ) * Real.log 2) := by
    have hknn : 0 ≤ (k : ℝ) * Real.log 2 := by positivity
    have h1 : (-0.2160 : ℝ) ≤ strip2f1 := le_of_lt hf1l
    exact mul_le_mul_of_nonneg_right h1 hknn
  change (13 / 40 : ℝ) * Real.log ((2 ^ k : ℕ) : ℝ) ^ 2 ≤
    truncatedSelbergDenominator (sgBoundingSieve x (2 ^ k)) (2 ^ k)
  rw [log_two_pow_nat]
  set u : ℝ := (k : ℝ) * Real.log 2 with hu
  have huquad : (13 / 40 : ℝ) * u ^ 2 ≤ u ^ 2 / 3 + strip2f1 * u + strip2f0 -
      4 * (1 / 2 : ℝ) ^ k := by
    have hfactor : (0.113 : ℝ) ≤ u / 120 - (0.2160 : ℝ) := by
      nlinarith [hklo]
    have hmain : (0.2160 : ℝ) * u ≤ u ^ 2 / 120 := by
      have hunn : 0 ≤ u := by positivity
      nlinarith [hklo, hunn]
    nlinarith [hf1term, hf0l, hcorr, hmain]
  exact huquad.trans hbase

/-- The `2^160` instance with the refined denominator and the refined
polynomial remainder: constant 28.  Parallel to
`piSG_le_40_of_two_pow160_le`, which is unchanged. -/
theorem piSG_le_28_of_two_pow160_le {x : ℕ} (hx : 2 ^ 160 ≤ x) :
    (piSG x : ℝ) ≤ 28 * (x : ℝ) / (Real.log x) ^ 2 := by
  let L : ℕ := Nat.log 2 x
  let k : ℕ := (57 * L) / 160
  have hx0 : x ≠ 0 := by omega
  have hL : 160 ≤ L := by
    dsimp [L]
    exact (Nat.le_log_iff_pow_le Nat.one_lt_two hx0).mpr hx
  have hk1 : 1 ≤ k := by omega
  have hx1 : 1 < x := by omega
  have hD := sg160_refined_denominator_ge_13_40_log_sq x hx
  have hpack := piSG_le_of_denominator_bound_refined x (2 ^ k) k hk1 le_rfl
    (by norm_num : (0 : ℝ) < 13 / 40) hD
  have hratio := sg160_log_ratio_le_29_10 hx
  have hmain0 := one_div_mul_main_le_of_log_ratio x k hk1 hx1
    (by norm_num : (0 : ℝ) < 13 / 40)
    (by norm_num : (0 : ℝ) ≤ 29 / 10) hratio
  have hmaincoef : ((29 / 10 : ℝ) ^ 2 / (13 / 40 : ℝ)) ≤ 26 := by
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
  have hmain' : 1 / (13 / 40 : ℝ) * (x : ℝ) /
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

/-- The large-range endpoint with constant 30 from `2^99`: refined-polynomial
fixed pieces inside `[2^99, 2^160)` and the refined `2^160` tail at 28.
Parallel to `piSG_le_40_of_two_pow99_le`, which is unchanged. -/
theorem piSG_le_30_of_two_pow99_le {x : ℕ} (hx : 2 ^ 99 ≤ x) :
    (piSG x : ℝ) ≤ 30 * (x : ℝ) / (Real.log x) ^ 2 := by

  rcases lt_or_ge x (2 ^ 100) with h1 | h1
  · exact piSG_le_of_interval_numeric_40 x 32 99 100
      (by norm_num) (by norm_num) (by norm_num) hx h1
      fixedIntervalConst40_32_99_100_le_30

  rcases lt_or_ge x (2 ^ 102) with h2 | h2
  · exact piSG_le_of_interval_numeric_40 x 33 100 102
      (by norm_num) (by norm_num) (by norm_num) h1 h2
      fixedIntervalConst40_33_100_102_le_30

  rcases lt_or_ge x (2 ^ 105) with h3 | h3
  · exact piSG_le_of_interval_numeric_40 x 34 102 105
      (by norm_num) (by norm_num) (by norm_num) h2 h3
      fixedIntervalConst40_34_102_105_le_30

  rcases lt_or_ge x (2 ^ 108) with h4 | h4
  · exact piSG_le_of_interval_numeric_40 x 35 105 108
      (by norm_num) (by norm_num) (by norm_num) h3 h4
      fixedIntervalConst40_35_105_108_le_30

  rcases lt_or_ge x (2 ^ 113) with h5 | h5
  · exact piSG_le_of_interval_numeric_40 x 37 108 113
      (by norm_num) (by norm_num) (by norm_num) h4 h5
      fixedIntervalConst40_37_108_113_le_30

  rcases lt_or_ge x (2 ^ 120) with h6 | h6
  · exact piSG_le_of_interval_numeric_40 x 39 113 120
      (by norm_num) (by norm_num) (by norm_num) h5 h6
      fixedIntervalConst40_39_113_120_le_30

  rcases lt_or_ge x (2 ^ 129) with h7 | h7
  · exact piSG_le_of_interval_numeric_40 x 42 120 129
      (by norm_num) (by norm_num) (by norm_num) h6 h7
      fixedIntervalConst40_42_120_129_le_30

  rcases lt_or_ge x (2 ^ 142) with h8 | h8
  · exact piSG_le_of_interval_numeric_40 x 46 129 142
      (by norm_num) (by norm_num) (by norm_num) h7 h8
      fixedIntervalConst40_46_129_142_le_30

  rcases lt_or_ge x (2 ^ 160) with h9 | h9
  · exact piSG_le_of_interval_numeric_40 x 52 142 160
      (by norm_num) (by norm_num) (by norm_num) h8 h9
      fixedIntervalConst40_52_142_160_le_30

  exact piSG_le_const_mono (by norm_num) (piSG_le_28_of_two_pow160_le h9)

end PsiQ2
