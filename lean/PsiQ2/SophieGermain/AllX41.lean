import PsiQ2.SophieGermain.AllX40
import PsiQ2.SophieGermain.RefinedTail
import PsiQ2.SophieGermain.RefinedInterval41
import PsiQ2.SophieGermain.SmallRange210
import Mathlib.Tactic

/-!
All-`x` upper bound with the mod-210 small range at the re-optimised cutover
`2^39` (Brief 41, Workstream 1).

Brief 40 proved `piSG x ≤ x/14 + 79/14` but kept the `x/10 + 6` small range at
cutover `2^32`.  The stronger counting bound lets the cutover move up to
`2^39`, where the sieve pieces are cheaper: the uniform all-`x` constant drops
from 64 to 59 with no new mathematics beyond what Brief 40 already proved.
The cover: small range below `2^39` at cost `(39ℓ)²/14 + 79/14 ≈ 57.84`, ten
refined fixed-`k` pieces up to `2^99` (worst `(9; 40, 41)` at ≈ 58.11), and the
existing tail at 30 enlarged to 59.  Upper bounds only.
-/

namespace PsiQ2

/-- The all-`x` upper bound with constant 59, using the mod-210 small range
`piSG_le_fourteenth_add` at cutover `2^39`.  Worst fixed piece: `(9; 40, 41)`
at ≈ 58.11. -/
theorem piSG_le_59_of_two_le {x : ℕ} (hx : 2 ≤ x) :
    (piSG x : ℝ) ≤ 59 * (x : ℝ) / (Real.log x) ^ 2 := by
  rcases lt_or_ge x (2 ^ 39) with h0 | h0
  · exact piSG_le_of_small_range x 39 (by norm_num) (by norm_num) hx h0
      (piSG_le_fourteenth_add x) (by norm_num)
  rcases lt_or_ge x (2 ^ 40) with h1 | h1
  · exact piSG_le_of_interval_numeric_40 x 9 39 40
      (by norm_num) (by norm_num) (by norm_num) h0 h1
      fixedIntervalConst41_9_39_40_le_59

  rcases lt_or_ge x (2 ^ 41) with h2 | h2
  · exact piSG_le_of_interval_numeric_40 x 9 40 41
      (by norm_num) (by norm_num) (by norm_num) h1 h2
      fixedIntervalConst41_9_40_41_le_59

  rcases lt_or_ge x (2 ^ 42) with h3 | h3
  · exact piSG_le_of_interval_numeric_40 x 10 41 42
      (by norm_num) (by norm_num) (by norm_num) h2 h3
      fixedIntervalConst41_10_41_42_le_59

  rcases lt_or_ge x (2 ^ 44) with h4 | h4
  · exact piSG_le_of_interval_numeric_40 x 10 42 44
      (by norm_num) (by norm_num) (by norm_num) h3 h4
      fixedIntervalConst41_10_42_44_le_59

  rcases lt_or_ge x (2 ^ 47) with h5 | h5
  · exact piSG_le_of_interval_numeric_40 x 11 44 47
      (by norm_num) (by norm_num) (by norm_num) h4 h5
      fixedIntervalConst41_11_44_47_le_59

  rcases lt_or_ge x (2 ^ 51) with h6 | h6
  · exact piSG_le_of_interval_numeric_40 x 12 47 51
      (by norm_num) (by norm_num) (by norm_num) h5 h6
      fixedIntervalConst41_12_47_51_le_59

  rcases lt_or_ge x (2 ^ 56) with h7 | h7
  · exact piSG_le_of_interval_numeric_40 x 13 51 56
      (by norm_num) (by norm_num) (by norm_num) h6 h7
      fixedIntervalConst41_13_51_56_le_59

  rcases lt_or_ge x (2 ^ 65) with h8 | h8
  · exact piSG_le_of_interval_numeric_40 x 15 56 65
      (by norm_num) (by norm_num) (by norm_num) h7 h8
      fixedIntervalConst41_15_56_65_le_59

  rcases lt_or_ge x (2 ^ 79) with h9 | h9
  · exact piSG_le_of_interval_numeric_40 x 19 65 79
      (by norm_num) (by norm_num) (by norm_num) h8 h9
      fixedIntervalConst41_19_65_79_le_59

  rcases lt_or_ge x (2 ^ 99) with h10 | h10
  · exact piSG_le_of_interval_numeric_40 x 23 79 99
      (by norm_num) (by norm_num) (by norm_num) h9 h10
      fixedIntervalConst41_23_79_99_le_59

  exact piSG_le_const_mono (by norm_num) (piSG_le_30_of_two_pow99_le h10)

/-- Round intermediate numeral 60, an immediate consequence of the
59-endpoint (the cover permits 59, so every larger numeral is trivial;
60 is the round ten above it). -/
theorem piSG_le_60_of_two_le {x : ℕ} (hx : 2 ≤ x) :
    (piSG x : ℝ) ≤ 60 * (x : ℝ) / (Real.log x) ^ 2 :=
  piSG_le_const_mono (by norm_num) (piSG_le_59_of_two_le hx)

end PsiQ2
