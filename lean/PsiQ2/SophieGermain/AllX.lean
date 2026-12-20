import PsiQ2.SophieGermain.ThresholdBounds
import PsiQ2.SophieGermain.SmallRange
import PsiQ2.SophieGermain.RefinedInterval
import Mathlib.Tactic

/-!
Uniform explicit upper bounds for `π_SG(x)` valid for every `x ≥ 2`.

The range `x ≥ 2` is covered in three pieces: an elementary counting bound for
small `x`, a few fixed-`k` dyadic intervals in the middle, and the `x ≥ 2^99`
bound `piSG_le_48_of_two_pow99_le`.  These are upper bounds only.
-/

namespace PsiQ2

/-- The elementary bound `(log x)^2 ≤ x` for `x ≥ 1`. -/
theorem log_sq_le_self {x : ℝ} (hx : 1 ≤ x) : (Real.log x) ^ 2 ≤ x := by
  have hxpos : 0 < x := by linarith
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg hx
  set L := Real.log x with hL
  have h1 : 1 + L / 4 ≤ Real.exp (L / 4) := by
    have := Real.add_one_le_exp (L / 4)
    linarith
  have h2 : Real.exp (L / 4) ^ 4 = x := by
    rw [← Real.exp_nat_mul]
    push_cast
    rw [show (4 : ℝ) * (L / 4) = L by ring, hL, Real.exp_log hxpos]
  have h3 : (1 + L / 4) ^ 4 ≤ Real.exp (L / 4) ^ 4 :=
    pow_le_pow_left₀ (by positivity) h1 4
  have h4 : (1 + L / 4) ^ 4 - L ^ 2 =
      (1 - L / 4) ^ 2 * ((1 + L / 4) ^ 2 + L) := by ring
  have h5 : 0 ≤ (1 - L / 4) ^ 2 * ((1 + L / 4) ^ 2 + L) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  linarith

/-- Packaging of a counting bound `π_SG(x) ≤ x/q + c₀` on `2 ≤ x < 2^a`. -/
theorem piSG_le_of_small_range (x a : ℕ) {q c0 C : ℝ} (hq : 0 < q) (hc0 : 0 ≤ c0)
    (hx : 2 ≤ x) (hxa : x < 2 ^ a)
    (hbound : (piSG x : ℝ) ≤ (x : ℝ) / q + c0)
    (hC : ((a : ℝ) * (6931471808 / 10000000000 : ℝ)) ^ 2 / q + c0 ≤ C) :
    (piSG x : ℝ) ≤ C * (x : ℝ) / (Real.log x) ^ 2 := by
  have hx1 : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
  have hxpos : (0 : ℝ) < x := by linarith
  have hLpos : 0 < Real.log x := Real.log_pos hx1
  have hL2x : (Real.log x) ^ 2 ≤ x := log_sq_le_self hx1.le
  have hlhi : Real.log 2 ≤ (6931471808 / 10000000000 : ℝ) := by
    have h := Real.log_two_lt_d9
    norm_num at h ⊢
    linarith
  have hxlt : (x : ℝ) < ((2 ^ a : ℕ) : ℝ) := by exact_mod_cast hxa
  have hlogx : Real.log x < (a : ℝ) * Real.log 2 := by
    have hlt := Real.log_lt_log hxpos hxlt
    have hpowcast : ((2 ^ a : ℕ) : ℝ) = (2 : ℝ) ^ a := by norm_num
    rw [hpowcast, Real.log_pow] at hlt
    exact hlt
  have hLa : Real.log x ≤ (a : ℝ) * (6931471808 / 10000000000 : ℝ) :=
    hlogx.le.trans (mul_le_mul_of_nonneg_left hlhi (by positivity))
  have hLB : (Real.log x) ^ 2 ≤ ((a : ℝ) * (6931471808 / 10000000000 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hLpos.le hLa 2
  rw [le_div_iff₀ (pow_pos hLpos 2)]
  set B := ((a : ℝ) * (6931471808 / 10000000000 : ℝ)) ^ 2 with hB
  have h0 : (piSG x : ℝ) * (Real.log x) ^ 2 ≤ ((x : ℝ) / q + c0) * (Real.log x) ^ 2 :=
    mul_le_mul_of_nonneg_right hbound (sq_nonneg _)
  have h1 : (x : ℝ) / q * (Real.log x) ^ 2 ≤ (x : ℝ) / q * B :=
    mul_le_mul_of_nonneg_left hLB (by positivity)
  have h2 : c0 * (Real.log x) ^ 2 ≤ c0 * x := mul_le_mul_of_nonneg_left hL2x hc0
  have h3 : (x : ℝ) / q * B + c0 * x = (B / q + c0) * x := by ring
  have h4 : (B / q + c0) * x ≤ C * x := mul_le_mul_of_nonneg_right hC hxpos.le
  nlinarith

/-- Small range `2 ≤ x < 2^a` from the bound `π_SG(x) ≤ x/2 + 2`. -/
theorem piSG_le_of_small_range_half (x a : ℕ) {C : ℝ} (hx : 2 ≤ x) (hxa : x < 2 ^ a)
    (hC : ((a : ℝ) * (6931471808 / 10000000000 : ℝ)) ^ 2 / 2 + 2 ≤ C) :
    (piSG x : ℝ) ≤ C * (x : ℝ) / (Real.log x) ^ 2 :=
  piSG_le_of_small_range x a (by norm_num) (by norm_num) hx hxa (piSG_le_half_add x) hC

/-- Small range `2 ≤ x < 2^a` from the bound `π_SG(x) ≤ x/6 + 3`. -/
theorem piSG_le_of_small_range_sixth (x a : ℕ) {C : ℝ} (hx : 2 ≤ x) (hxa : x < 2 ^ a)
    (hC : ((a : ℝ) * (6931471808 / 10000000000 : ℝ)) ^ 2 / 6 + 3 ≤ C) :
    (piSG x : ℝ) ≤ C * (x : ℝ) / (Real.log x) ^ 2 :=
  piSG_le_of_small_range x a (by norm_num) (by norm_num) hx hxa (piSG_le_sixth_add x) hC

/-- Small range `2 ≤ x < 2^a` from the bound `π_SG(x) ≤ x/10 + 6`. -/
theorem piSG_le_of_small_range_tenth (x a : ℕ) {C : ℝ} (hx : 2 ≤ x) (hxa : x < 2 ^ a)
    (hC : ((a : ℝ) * (6931471808 / 10000000000 : ℝ)) ^ 2 / 10 + 6 ≤ C) :
    (piSG x : ℝ) ≤ C * (x : ℝ) / (Real.log x) ^ 2 :=
  piSG_le_of_small_range x a (by norm_num) (by norm_num) hx hxa (piSG_le_tenth_add x) hC

/-- A fixed-`k` dyadic interval bound with the constant checked numerically
against the nine-digit bounds for `log 2`. -/
theorem piSG_le_of_interval_numeric (x k a b : ℕ) {C : ℝ}
    (hk : 1 ≤ k) (ha : 3 ≤ a) (hab : a < b)
    (hxa : 2 ^ a ≤ x) (hxb : x < 2 ^ b)
    (hC : fixedDyadicIntervalConstantCleanUpper k a b
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ C) :
    (piSG x : ℝ) ≤ C * (x : ℝ) / (Real.log x) ^ 2 := by
  have hlo : (6931471803 / 10000000000 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    norm_num at h ⊢
    linarith
  have hhi : Real.log 2 ≤ (6931471808 / 10000000000 : ℝ) := by
    have h := Real.log_two_lt_d9
    norm_num at h ⊢
    linarith
  exact piSG_le_of_fixed_dyadic_interval_clean x k a b hk ha hab hxa hxb
    ((fixedConstantClean_le_upper k a b (by norm_num) hlo hhi).trans hC)

/-- Enlarging the constant. -/
theorem piSG_le_const_mono {x : ℕ} {c c' : ℝ} (hc : c ≤ c')
    (h : (piSG x : ℝ) ≤ c * (x : ℝ) / (Real.log x) ^ 2) :
    (piSG x : ℝ) ≤ c' * (x : ℝ) / (Real.log x) ^ 2 :=
  h.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg x)) (sq_nonneg _))

/-- A uniform bound valid for every `x ≥ 2`: `π_SG(x) ≤ 200 x / (log x)^2`.
Below `2^24` the elementary `half` counting bound is used, then fixed dyadic
intervals up to `2^99`, then `piSG_le_48_of_two_pow99_le`. -/
theorem piSG_le_200_of_two_le {x : ℕ} (hx : 2 ≤ x) :
    (piSG x : ℝ) ≤ 200 * (x : ℝ) / (Real.log x) ^ 2 := by
  rcases lt_or_ge x (2 ^ 24) with h0 | h0
  · exact piSG_le_of_small_range_half x 24 hx h0 (by norm_num)
  rcases lt_or_ge x (2 ^ 30) with h1 | h1
  · exact piSG_le_of_interval_numeric x 3 24 30 (by norm_num) (by norm_num) (by norm_num) h0 h1
      (by norm_num [fixedDyadicIntervalConstantCleanUpper])
  rcases lt_or_ge x (2 ^ 41) with h2 | h2
  · exact piSG_le_of_interval_numeric x 5 30 41 (by norm_num) (by norm_num) (by norm_num) h1 h2
      (by norm_num [fixedDyadicIntervalConstantCleanUpper])
  rcases lt_or_ge x (2 ^ 62) with h3 | h3
  · exact piSG_le_of_interval_numeric x 8 41 62 (by norm_num) (by norm_num) (by norm_num) h2 h3
      (by norm_num [fixedDyadicIntervalConstantCleanUpper])
  rcases lt_or_ge x (2 ^ 99) with h4 | h4
  · exact piSG_le_of_interval_numeric x 14 62 99 (by norm_num) (by norm_num) (by norm_num) h3 h4
      (by norm_num [fixedDyadicIntervalConstantCleanUpper])
  exact piSG_le_const_mono (by norm_num) (piSG_le_48_of_two_pow99_le h4)

/-- A uniform bound valid for every `x ≥ 2`: `π_SG(x) ≤ 150 x / (log x)^2`.
Below `2^24` the elementary `half` counting bound is used, then fixed dyadic
intervals up to `2^99`, then `piSG_le_48_of_two_pow99_le`. -/
theorem piSG_le_150_of_two_le {x : ℕ} (hx : 2 ≤ x) :
    (piSG x : ℝ) ≤ 150 * (x : ℝ) / (Real.log x) ^ 2 := by
  rcases lt_or_ge x (2 ^ 24) with h0 | h0
  · exact piSG_le_of_small_range_half x 24 hx h0 (by norm_num)
  rcases lt_or_ge x (2 ^ 27) with h1 | h1
  · exact piSG_le_of_interval_numeric x 3 24 27 (by norm_num) (by norm_num) (by norm_num) h0 h1
      (by norm_num [fixedDyadicIntervalConstantCleanUpper])
  rcases lt_or_ge x (2 ^ 32) with h2 | h2
  · exact piSG_le_of_interval_numeric x 4 27 32 (by norm_num) (by norm_num) (by norm_num) h1 h2
      (by norm_num [fixedDyadicIntervalConstantCleanUpper])
  rcases lt_or_ge x (2 ^ 38) with h3 | h3
  · exact piSG_le_of_interval_numeric x 5 32 38 (by norm_num) (by norm_num) (by norm_num) h2 h3
      (by norm_num [fixedDyadicIntervalConstantCleanUpper])
  rcases lt_or_ge x (2 ^ 49) with h4 | h4
  · exact piSG_le_of_interval_numeric x 7 38 49 (by norm_num) (by norm_num) (by norm_num) h3 h4
      (by norm_num [fixedDyadicIntervalConstantCleanUpper])
  rcases lt_or_ge x (2 ^ 69) with h5 | h5
  · exact piSG_le_of_interval_numeric x 11 49 69 (by norm_num) (by norm_num) (by norm_num) h4 h5
      (by norm_num [fixedDyadicIntervalConstantCleanUpper])
  rcases lt_or_ge x (2 ^ 99) with h6 | h6
  · exact piSG_le_of_interval_numeric x 15 69 99 (by norm_num) (by norm_num) (by norm_num) h5 h6
      (by norm_num [fixedDyadicIntervalConstantCleanUpper])
  exact piSG_le_const_mono (by norm_num) (piSG_le_48_of_two_pow99_le h6)

/-- A uniform bound valid for every `x ≥ 2`: `π_SG(x) ≤ 110 x / (log x)^2`.
Below `2^35` the elementary `sixth` counting bound is used, then fixed dyadic
intervals up to `2^99`, then `piSG_le_48_of_two_pow99_le`. -/
theorem piSG_le_110_of_two_le {x : ℕ} (hx : 2 ≤ x) :
    (piSG x : ℝ) ≤ 110 * (x : ℝ) / (Real.log x) ^ 2 := by
  rcases lt_or_ge x (2 ^ 35) with h0 | h0
  · exact piSG_le_of_small_range_sixth x 35 hx h0 (by norm_num)
  rcases lt_or_ge x (2 ^ 38) with h1 | h1
  · exact piSG_le_of_interval_numeric x 6 35 38 (by norm_num) (by norm_num) (by norm_num) h0 h1
      (by norm_num [fixedDyadicIntervalConstantCleanUpper])
  rcases lt_or_ge x (2 ^ 42) with h2 | h2
  · exact piSG_le_of_interval_numeric x 7 38 42 (by norm_num) (by norm_num) (by norm_num) h1 h2
      (by norm_num [fixedDyadicIntervalConstantCleanUpper])
  rcases lt_or_ge x (2 ^ 48) with h3 | h3
  · exact piSG_le_of_interval_numeric x 8 42 48 (by norm_num) (by norm_num) (by norm_num) h2 h3
      (by norm_num [fixedDyadicIntervalConstantCleanUpper])
  rcases lt_or_ge x (2 ^ 58) with h4 | h4
  · exact piSG_le_of_interval_numeric x 10 48 58 (by norm_num) (by norm_num) (by norm_num) h3 h4
      (by norm_num [fixedDyadicIntervalConstantCleanUpper])
  rcases lt_or_ge x (2 ^ 76) with h5 | h5
  · exact piSG_le_of_interval_numeric x 14 58 76 (by norm_num) (by norm_num) (by norm_num) h4 h5
      (by norm_num [fixedDyadicIntervalConstantCleanUpper])
  rcases lt_or_ge x (2 ^ 99) with h6 | h6
  · exact piSG_le_of_interval_numeric x 18 76 99 (by norm_num) (by norm_num) (by norm_num) h5 h6
      (by norm_num [fixedDyadicIntervalConstantCleanUpper])
  exact piSG_le_const_mono (by norm_num) (piSG_le_48_of_two_pow99_le h6)

/-- A uniform bound valid for every `x ≥ 2`: `π_SG(x) ≤ 100 x / (log x)^2`.
Below `2^44` the elementary `tenth` counting bound is used, then fixed dyadic
intervals up to `2^99`, then `piSG_le_48_of_two_pow99_le`. -/
theorem piSG_le_100_of_two_le {x : ℕ} (hx : 2 ≤ x) :
    (piSG x : ℝ) ≤ 100 * (x : ℝ) / (Real.log x) ^ 2 := by
  rcases lt_or_ge x (2 ^ 44) with h0 | h0
  · exact piSG_le_of_small_range_tenth x 44 hx h0 (by norm_num)
  rcases lt_or_ge x (2 ^ 49) with h1 | h1
  · exact piSG_le_of_interval_numeric x 9 44 49 (by norm_num) (by norm_num) (by norm_num) h0 h1
      (by norm_num [fixedDyadicIntervalConstantCleanUpper])
  rcases lt_or_ge x (2 ^ 57) with h2 | h2
  · exact piSG_le_of_interval_numeric x 11 49 57 (by norm_num) (by norm_num) (by norm_num) h1 h2
      (by norm_num [fixedDyadicIntervalConstantCleanUpper])
  rcases lt_or_ge x (2 ^ 70) with h3 | h3
  · exact piSG_le_of_interval_numeric x 13 57 70 (by norm_num) (by norm_num) (by norm_num) h2 h3
      (by norm_num [fixedDyadicIntervalConstantCleanUpper])
  rcases lt_or_ge x (2 ^ 94) with h4 | h4
  · exact piSG_le_of_interval_numeric x 18 70 94 (by norm_num) (by norm_num) (by norm_num) h3 h4
      (by norm_num [fixedDyadicIntervalConstantCleanUpper])
  rcases lt_or_ge x (2 ^ 99) with h5 | h5
  · exact piSG_le_of_interval_numeric x 19 94 99 (by norm_num) (by norm_num) (by norm_num) h4 h5
      (by norm_num [fixedDyadicIntervalConstantCleanUpper])
  exact piSG_le_const_mono (by norm_num) (piSG_le_48_of_two_pow99_le h5)


/-- The all-`x` upper bound with constant 84, using the refined denominator
bound of Brief 39.  The cover: small-range counting below `2^38`, refined
fixed-`k` pieces up to `2^99`, and the existing tail. -/
theorem piSG_le_84_of_two_le {x : ℕ} (hx : 2 ≤ x) :
    (piSG x : ℝ) ≤ 84 * (x : ℝ) / (Real.log x) ^ 2 := by
  rcases lt_or_ge x (2 ^ 38) with h0 | h0
  · exact piSG_le_of_small_range_tenth x 38 hx h0 (by norm_num)
  rcases lt_or_ge x (2 ^ 39) with h1 | h1
  · exact piSG_le_of_interval_numeric_refined x 7 38 39
      (by norm_num) (by norm_num) (by norm_num) h0 h1
      fixedIntervalRefinedConst_7_38_39_le_84
  rcases lt_or_ge x (2 ^ 40) with h2 | h2
  · exact piSG_le_of_interval_numeric_refined x 7 39 40
      (by norm_num) (by norm_num) (by norm_num) h1 h2
      fixedIntervalRefinedConst_7_39_40_le_84
  rcases lt_or_ge x (2 ^ 41) with h3 | h3
  · exact piSG_le_of_interval_numeric_refined x 8 40 41
      (by norm_num) (by norm_num) (by norm_num) h2 h3
      fixedIntervalRefinedConst_8_40_41_le_84
  rcases lt_or_ge x (2 ^ 43) with h4 | h4
  · exact piSG_le_of_interval_numeric_refined x 8 41 43
      (by norm_num) (by norm_num) (by norm_num) h3 h4
      fixedIntervalRefinedConst_8_41_43_le_84
  rcases lt_or_ge x (2 ^ 45) with h5 | h5
  · exact piSG_le_of_interval_numeric_refined x 9 43 45
      (by norm_num) (by norm_num) (by norm_num) h4 h5
      fixedIntervalRefinedConst_9_43_45_le_84
  rcases lt_or_ge x (2 ^ 48) with h6 | h6
  · exact piSG_le_of_interval_numeric_refined x 9 45 48
      (by norm_num) (by norm_num) (by norm_num) h5 h6
      fixedIntervalRefinedConst_9_45_48_le_84
  rcases lt_or_ge x (2 ^ 53) with h7 | h7
  · exact piSG_le_of_interval_numeric_refined x 10 48 53
      (by norm_num) (by norm_num) (by norm_num) h6 h7
      fixedIntervalRefinedConst_10_48_53_le_84
  rcases lt_or_ge x (2 ^ 62) with h8 | h8
  · exact piSG_le_of_interval_numeric_refined x 12 53 62
      (by norm_num) (by norm_num) (by norm_num) h7 h8
      fixedIntervalRefinedConst_12_53_62_le_84
  rcases lt_or_ge x (2 ^ 78) with h9 | h9
  · exact piSG_le_of_interval_numeric_refined x 15 62 78
      (by norm_num) (by norm_num) (by norm_num) h8 h9
      fixedIntervalRefinedConst_15_62_78_le_84
  rcases lt_or_ge x (2 ^ 99) with h10 | h10
  · exact piSG_le_of_interval_numeric_refined x 19 78 99
      (by norm_num) (by norm_num) (by norm_num) h9 h10
      fixedIntervalRefinedConst_19_78_99_le_84
  exact piSG_le_const_mono (by norm_num) (piSG_le_48_of_two_pow99_le h10)

/-- The large-range endpoint with constant 40 from `2^99`, using refined
pieces inside `[2^99, 2^160)` and the existing `2^160` tail. -/
theorem piSG_le_40_of_two_pow99_le {x : ℕ} (hx : 2 ^ 99 ≤ x) :
    (piSG x : ℝ) ≤ 40 * (x : ℝ) / (Real.log x) ^ 2 := by
  rcases lt_or_ge x (2 ^ 106) with h1 | h1
  · exact piSG_le_of_interval_numeric_refined x 30 99 106
      (by norm_num) (by norm_num) (by norm_num) hx h1
      fixedIntervalRefinedConst_30_99_106_le_40
  rcases lt_or_ge x (2 ^ 117) with h2 | h2
  · exact piSG_le_of_interval_numeric_refined x 33 106 117
      (by norm_num) (by norm_num) (by norm_num) h1 h2
      fixedIntervalRefinedConst_33_106_117_le_40
  rcases lt_or_ge x (2 ^ 134) with h3 | h3
  · exact piSG_le_of_interval_numeric_refined x 38 117 134
      (by norm_num) (by norm_num) (by norm_num) h2 h3
      fixedIntervalRefinedConst_38_117_134_le_40
  rcases lt_or_ge x (2 ^ 160) with h4 | h4
  · exact piSG_le_of_interval_numeric_refined x 45 134 160
      (by norm_num) (by norm_num) (by norm_num) h3 h4
      fixedIntervalRefinedConst_45_134_160_le_40
  exact piSG_le_40_of_two_pow160_le h4

end PsiQ2
