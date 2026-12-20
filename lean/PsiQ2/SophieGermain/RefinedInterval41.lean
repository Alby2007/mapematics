import PsiQ2.SophieGermain.RefinedInterval40
import Mathlib.Tactic

/-!
Numeric instances for the Brief 41 Workstream 1 cover (cutover `2^39`,
small range `x/14 + 79/14`).  The pieces reuse the Brief 40 machinery
(`fixedDyadicIntervalConstant40Upper`, the refined-polynomial remainder);
only the intervals and the target numeral 59 are new.  Upper bounds only.
-/

namespace PsiQ2

/-- Numeric instance: the refined-polynomial constant for `(k, a, b) = (9, 39, 40)`,
target numeral 59 (Brief 41 cover). -/
theorem fixedIntervalConst41_9_39_40_le_59 :
    fixedDyadicIntervalConstant40Upper 9 39 40
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (59 : ℝ) := by
  norm_num [fixedDyadicIntervalConstant40Upper, sgRemPoly6]

/-- Numeric instance: the refined-polynomial constant for `(k, a, b) = (9, 40, 41)`,
target numeral 59 (Brief 41 cover). -/
theorem fixedIntervalConst41_9_40_41_le_59 :
    fixedDyadicIntervalConstant40Upper 9 40 41
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (59 : ℝ) := by
  norm_num [fixedDyadicIntervalConstant40Upper, sgRemPoly6]

/-- Numeric instance: the refined-polynomial constant for `(k, a, b) = (10, 41, 42)`,
target numeral 59 (Brief 41 cover). -/
theorem fixedIntervalConst41_10_41_42_le_59 :
    fixedDyadicIntervalConstant40Upper 10 41 42
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (59 : ℝ) := by
  norm_num [fixedDyadicIntervalConstant40Upper, sgRemPoly6]

/-- Numeric instance: the refined-polynomial constant for `(k, a, b) = (10, 42, 44)`,
target numeral 59 (Brief 41 cover). -/
theorem fixedIntervalConst41_10_42_44_le_59 :
    fixedDyadicIntervalConstant40Upper 10 42 44
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (59 : ℝ) := by
  norm_num [fixedDyadicIntervalConstant40Upper, sgRemPoly6]

/-- Numeric instance: the refined-polynomial constant for `(k, a, b) = (11, 44, 47)`,
target numeral 59 (Brief 41 cover). -/
theorem fixedIntervalConst41_11_44_47_le_59 :
    fixedDyadicIntervalConstant40Upper 11 44 47
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (59 : ℝ) := by
  norm_num [fixedDyadicIntervalConstant40Upper, sgRemPoly6]

/-- Numeric instance: the refined-polynomial constant for `(k, a, b) = (12, 47, 51)`,
target numeral 59 (Brief 41 cover). -/
theorem fixedIntervalConst41_12_47_51_le_59 :
    fixedDyadicIntervalConstant40Upper 12 47 51
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (59 : ℝ) := by
  norm_num [fixedDyadicIntervalConstant40Upper, sgRemPoly6]

/-- Numeric instance: the refined-polynomial constant for `(k, a, b) = (13, 51, 56)`,
target numeral 59 (Brief 41 cover). -/
theorem fixedIntervalConst41_13_51_56_le_59 :
    fixedDyadicIntervalConstant40Upper 13 51 56
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (59 : ℝ) := by
  norm_num [fixedDyadicIntervalConstant40Upper, sgRemPoly6]

/-- Numeric instance: the refined-polynomial constant for `(k, a, b) = (15, 56, 65)`,
target numeral 59 (Brief 41 cover). -/
theorem fixedIntervalConst41_15_56_65_le_59 :
    fixedDyadicIntervalConstant40Upper 15 56 65
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (59 : ℝ) := by
  norm_num [fixedDyadicIntervalConstant40Upper, sgRemPoly6]

/-- Numeric instance: the refined-polynomial constant for `(k, a, b) = (19, 65, 79)`,
target numeral 59 (Brief 41 cover). -/
theorem fixedIntervalConst41_19_65_79_le_59 :
    fixedDyadicIntervalConstant40Upper 19 65 79
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (59 : ℝ) := by
  norm_num [fixedDyadicIntervalConstant40Upper, sgRemPoly6]

/-- Numeric instance: the refined-polynomial constant for `(k, a, b) = (23, 79, 99)`,
target numeral 59 (Brief 41 cover). -/
theorem fixedIntervalConst41_23_79_99_le_59 :
    fixedDyadicIntervalConstant40Upper 23 79 99
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (59 : ℝ) := by
  norm_num [fixedDyadicIntervalConstant40Upper, sgRemPoly6]

end PsiQ2
