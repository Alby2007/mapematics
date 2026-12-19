import PsiQ2.Parametric.Bounds

/-!
# The `q = 3` instance of the residual bound
-/

namespace PsiQ2

universe u

/-- The numerical input bundle at `q = 3` and `c = 679/2623`, discharged by
the arithmetic proved in `PsiQ2.General.CyclicArithmetic`. -/
theorem q3_hypotheses : Q2Hypotheses 3 (679 / 2623 : ℚ) where
  q_prime := Nat.prime_three
  q_odd := by norm_num
  c_pos := by norm_num
  step1 := fun r hrprime _hqr => q3_step1_arithmetic hrprime
  case3 := fun r hrprime hqr => q3_case3_arithmetic hrprime hqr
  step4b := q3_step4b_arithmetic

/-- The residual `q²` theorem, obtained as an instance of the parametric
framework theorem. -/
theorem main (G : Type u) [Group G] [Fintype G] : ResidualQ2Statement G := by
  intro hodd h3 h9 hnonnil
  exact parametric_bound q3_hypotheses G hodd h3 h9 hnonnil

end PsiQ2
