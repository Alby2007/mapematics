import PsiQ2.Parametric.Bounds

/-!
# The `q = 3` instance of the residual bound
-/

namespace PsiQ2

universe u

/-- The residual `q²` theorem, with the final prime-index input instantiated. -/
theorem main (G : Type u) [Group G] [Fintype G] : ResidualQ2Statement G :=
  main_conditional_v3 thm31Statement_proved G

end PsiQ2
