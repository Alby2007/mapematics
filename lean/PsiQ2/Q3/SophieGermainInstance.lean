import PsiQ2.Parametric.SophieGermain
import PsiQ2.Q3.Equality

/-!
# The `q = 3` Sophie Germain instance

This short compatibility module rewrites the frozen `main_sharp` constant as
`sgBound 3`, making explicit that the original sharp theorem is the first
Sophie Germain case.
-/

namespace PsiQ2

universe u

/-- `main_sharp`, with its numerical endpoint written as the Sophie Germain
configuration value at `q = 3`. -/
theorem main_sharp_is_sg_q3_instance (G : Type u) [Group G] [Fintype G]
    (hodd : ¬ 2 ∣ Fintype.card G) (h3 : (Fintype.card G).minFac = 3)
    (h9 : 9 ∣ Fintype.card G) (hnn : ¬ Group.IsNilpotent G) :
    psiRatio G ≤ sgBound 3 ∧ (psiRatio G = sgBound 3 ↔ IsExtremal63 G) := by
  rw [sgBound_three]
  exact main_sharp G hodd h3 h9 hnn

end PsiQ2
