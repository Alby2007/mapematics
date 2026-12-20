import PsiQ2.SophieGermain.AllX
import PsiQ2.SophieGermain.RefinedInterval40
import Mathlib.Tactic

/-!
All-`x` upper bounds with the refined polynomial remainder (Brief 40).

The refined divisor remainder `S₆(y) ≤ y·Q₆(log y)` of
`SharpenedErrorRefined.lean` lowers every fixed-interval constant, so the
uniform all-`x` constant drops from 84 (Brief 39) to 64.  The cover: small-range
counting below `2^32`, thirteen refined fixed-`k` pieces up to `2^99`, and the
existing tail.  Upper bounds only.
-/

namespace PsiQ2


/-- The all-`x` upper bound with constant 64, using the refined polynomial
remainder of Brief 40.  Worst fixed piece: `(7; 34, 35)` at ≈ 63.84. -/
theorem piSG_le_64_of_two_le {x : ℕ} (hx : 2 ≤ x) :
    (piSG x : ℝ) ≤ 64 * (x : ℝ) / (Real.log x) ^ 2 := by
  rcases lt_or_ge x (2 ^ 32) with h0 | h0
  · exact piSG_le_of_small_range_tenth x 32 hx h0 (by norm_num)

  rcases lt_or_ge x (2 ^ 33) with h1 | h1
  · exact piSG_le_of_interval_numeric_40 x 7 32 33
      (by norm_num) (by norm_num) (by norm_num) h0 h1
      fixedIntervalConst40_7_32_33_le_64

  rcases lt_or_ge x (2 ^ 34) with h2 | h2
  · exact piSG_le_of_interval_numeric_40 x 7 33 34
      (by norm_num) (by norm_num) (by norm_num) h1 h2
      fixedIntervalConst40_7_33_34_le_64

  rcases lt_or_ge x (2 ^ 35) with h3 | h3
  · exact piSG_le_of_interval_numeric_40 x 7 34 35
      (by norm_num) (by norm_num) (by norm_num) h2 h3
      fixedIntervalConst40_7_34_35_le_64

  rcases lt_or_ge x (2 ^ 36) with h4 | h4
  · exact piSG_le_of_interval_numeric_40 x 8 35 36
      (by norm_num) (by norm_num) (by norm_num) h3 h4
      fixedIntervalConst40_8_35_36_le_64

  rcases lt_or_ge x (2 ^ 38) with h5 | h5
  · exact piSG_le_of_interval_numeric_40 x 8 36 38
      (by norm_num) (by norm_num) (by norm_num) h4 h5
      fixedIntervalConst40_8_36_38_le_64

  rcases lt_or_ge x (2 ^ 40) with h6 | h6
  · exact piSG_le_of_interval_numeric_40 x 9 38 40
      (by norm_num) (by norm_num) (by norm_num) h5 h6
      fixedIntervalConst40_9_38_40_le_64

  rcases lt_or_ge x (2 ^ 42) with h7 | h7
  · exact piSG_le_of_interval_numeric_40 x 9 40 42
      (by norm_num) (by norm_num) (by norm_num) h6 h7
      fixedIntervalConst40_9_40_42_le_64

  rcases lt_or_ge x (2 ^ 46) with h8 | h8
  · exact piSG_le_of_interval_numeric_40 x 10 42 46
      (by norm_num) (by norm_num) (by norm_num) h7 h8
      fixedIntervalConst40_10_42_46_le_64

  rcases lt_or_ge x (2 ^ 51) with h9 | h9
  · exact piSG_le_of_interval_numeric_40 x 11 46 51
      (by norm_num) (by norm_num) (by norm_num) h8 h9
      fixedIntervalConst40_11_46_51_le_64

  rcases lt_or_ge x (2 ^ 59) with h10 | h10
  · exact piSG_le_of_interval_numeric_40 x 13 51 59
      (by norm_num) (by norm_num) (by norm_num) h9 h10
      fixedIntervalConst40_13_51_59_le_64

  rcases lt_or_ge x (2 ^ 72) with h11 | h11
  · exact piSG_le_of_interval_numeric_40 x 16 59 72
      (by norm_num) (by norm_num) (by norm_num) h10 h11
      fixedIntervalConst40_16_59_72_le_64

  rcases lt_or_ge x (2 ^ 95) with h12 | h12
  · exact piSG_le_of_interval_numeric_40 x 21 72 95
      (by norm_num) (by norm_num) (by norm_num) h11 h12
      fixedIntervalConst40_21_72_95_le_64

  rcases lt_or_ge x (2 ^ 99) with h13 | h13
  · exact piSG_le_of_interval_numeric_40 x 22 95 99
      (by norm_num) (by norm_num) (by norm_num) h12 h13
      fixedIntervalConst40_22_95_99_le_64

  exact piSG_le_const_mono (by norm_num) (piSG_le_40_of_two_pow99_le h13)

/-- Intermediate round constant 70, immediate from the 64 cover. -/
theorem piSG_le_70_of_two_le {x : ℕ} (hx : 2 ≤ x) :
    (piSG x : ℝ) ≤ 70 * (x : ℝ) / (Real.log x) ^ 2 :=
  piSG_le_const_mono (by norm_num) (piSG_le_64_of_two_le hx)

/-- Intermediate round constant 80, immediate from the 64 cover. -/
theorem piSG_le_80_of_two_le {x : ℕ} (hx : 2 ≤ x) :
    (piSG x : ℝ) ≤ 80 * (x : ℝ) / (Real.log x) ^ 2 :=
  piSG_le_const_mono (by norm_num) (piSG_le_64_of_two_le hx)

end PsiQ2
