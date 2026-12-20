import PsiQ2.SophieGermain.AllX41
import PsiQ2.SophieGermain.RefinedTail
import PsiQ2.SophieGermain.RefinedInterval42
import PsiQ2.SophieGermain.SmallRange210
import Mathlib.Tactic

/-!
All-`x` upper bound with the family denominator bound at cutover `2^33`
(Brief 42, Step 3).

The family closed form `L²/3 + famC1·L + famC0 − famCorr k` of
`FamilyClosedForm.lean` is a stronger denominator bound than the strip-2 form
of Briefs 39–41, so the pieces are cheap enough that the cutover drops from
`2^39` to `2^33` and the uniform all-`x` constant drops from 59 to 46.
The cover: small range below `2^33` at cost `(33ℓ)²/14 + 79/14 ≈ 43.02`
(mod-210 counting bound `piSG_le_fourteenth_add`), fourteen refined fixed-`k`
pieces up to `2^99` (worst `(8; 35, 36)` at ≈ 45.30), and the existing tail at
30 enlarged to 46.  Upper bounds only.
-/

namespace PsiQ2

/-- The all-`x` upper bound with constant 46, using the family denominator
bound.  Worst fixed piece: `(8; 35, 36)` at ≈ 45.30. -/
theorem piSG_le_46_of_two_le {x : ℕ} (hx : 2 ≤ x) :
    (piSG x : ℝ) ≤ 46 * (x : ℝ) / (Real.log x) ^ 2 := by
  rcases lt_or_ge x (2 ^ 33) with h0 | h0
  · exact piSG_le_of_small_range x 33 (by norm_num) (by norm_num) hx h0
      (piSG_le_fourteenth_add x) (by norm_num)
  rcases lt_or_ge x (2 ^ 34) with h1 | h1
  · exact piSG_le_of_interval_numeric_42 x 7 33 34
      (by norm_num) (by norm_num) (by norm_num) h0 h1
      fixedIntervalConst42_7_33_34_le_46

  rcases lt_or_ge x (2 ^ 35) with h2 | h2
  · exact piSG_le_of_interval_numeric_42 x 7 34 35
      (by norm_num) (by norm_num) (by norm_num) h1 h2
      fixedIntervalConst42_7_34_35_le_46

  rcases lt_or_ge x (2 ^ 36) with h3 | h3
  · exact piSG_le_of_interval_numeric_42 x 8 35 36
      (by norm_num) (by norm_num) (by norm_num) h2 h3
      fixedIntervalConst42_8_35_36_le_46

  rcases lt_or_ge x (2 ^ 37) with h4 | h4
  · exact piSG_le_of_interval_numeric_42 x 8 36 37
      (by norm_num) (by norm_num) (by norm_num) h3 h4
      fixedIntervalConst42_8_36_37_le_46

  rcases lt_or_ge x (2 ^ 38) with h5 | h5
  · exact piSG_le_of_interval_numeric_42 x 8 37 38
      (by norm_num) (by norm_num) (by norm_num) h4 h5
      fixedIntervalConst42_8_37_38_le_46

  rcases lt_or_ge x (2 ^ 39) with h6 | h6
  · exact piSG_le_of_interval_numeric_42 x 8 38 39
      (by norm_num) (by norm_num) (by norm_num) h5 h6
      fixedIntervalConst42_8_38_39_le_46

  rcases lt_or_ge x (2 ^ 41) with h7 | h7
  · exact piSG_le_of_interval_numeric_42 x 9 39 41
      (by norm_num) (by norm_num) (by norm_num) h6 h7
      fixedIntervalConst42_9_39_41_le_46

  rcases lt_or_ge x (2 ^ 43) with h8 | h8
  · exact piSG_le_of_interval_numeric_42 x 9 41 43
      (by norm_num) (by norm_num) (by norm_num) h7 h8
      fixedIntervalConst42_9_41_43_le_46

  rcases lt_or_ge x (2 ^ 46) with h9 | h9
  · exact piSG_le_of_interval_numeric_42 x 10 43 46
      (by norm_num) (by norm_num) (by norm_num) h8 h9
      fixedIntervalConst42_10_43_46_le_46

  rcases lt_or_ge x (2 ^ 50) with h10 | h10
  · exact piSG_le_of_interval_numeric_42 x 11 46 50
      (by norm_num) (by norm_num) (by norm_num) h9 h10
      fixedIntervalConst42_11_46_50_le_46

  rcases lt_or_ge x (2 ^ 56) with h11 | h11
  · exact piSG_le_of_interval_numeric_42 x 13 50 56
      (by norm_num) (by norm_num) (by norm_num) h10 h11
      fixedIntervalConst42_13_50_56_le_46

  rcases lt_or_ge x (2 ^ 65) with h12 | h12
  · exact piSG_le_of_interval_numeric_42 x 15 56 65
      (by norm_num) (by norm_num) (by norm_num) h11 h12
      fixedIntervalConst42_15_56_65_le_46

  rcases lt_or_ge x (2 ^ 78) with h13 | h13
  · exact piSG_le_of_interval_numeric_42 x 18 65 78
      (by norm_num) (by norm_num) (by norm_num) h12 h13
      fixedIntervalConst42_18_65_78_le_46

  rcases lt_or_ge x (2 ^ 99) with h14 | h14
  · exact piSG_le_of_interval_numeric_42 x 24 78 99
      (by norm_num) (by norm_num) (by norm_num) h13 h14
      fixedIntervalConst42_24_78_99_le_46

  exact piSG_le_const_mono (by norm_num) (piSG_le_30_of_two_pow99_le h14)

/-- Round intermediate numeral 50, an immediate consequence of the
46-endpoint (the round ten above the best cover numeral). -/
theorem piSG_le_50_of_two_le {x : ℕ} (hx : 2 ≤ x) :
    (piSG x : ℝ) ≤ 50 * (x : ℝ) / (Real.log x) ^ 2 :=
  piSG_le_const_mono (by norm_num) (piSG_le_46_of_two_le hx)

/-- Round intermediate numeral 55, filling the gap between the new 46-endpoint
and the Brief 41 endpoint 59. -/
theorem piSG_le_55_of_two_le {x : ℕ} (hx : 2 ≤ x) :
    (piSG x : ℝ) ≤ 55 * (x : ℝ) / (Real.log x) ^ 2 :=
  piSG_le_const_mono (by norm_num) (piSG_le_46_of_two_le hx)

end PsiQ2
