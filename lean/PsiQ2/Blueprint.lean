import PsiQ2.Main

/-!
# Blueprint for the remaining conditional proof

This is the only file in the `PsiQ2` development permitted to contain `sorry`.
It is not imported by any other file.  The theorem below is therefore explicitly
a blueprint obligation, not a proved result.
-/

namespace PsiQ2

universe u

/-- Blueprint obligation for the residual `q²` theorem.

The four external inputs are explicit hypothesis arguments.  If this theorem is
instantiated with proofs of them, the conclusion is the reviewer-drafted bound.
At present the proof is incomplete; the `sorry` marks the remaining logical
assembly described in `DEPENDENCIES.md`. -/
theorem main_conditional
    (H_AAI : AAIStatement)
    (H_Thm9 : Thm9Statement)
    (H_Thm31 : Thm31Statement)
    (H_Lemma24 : Lemma24Statement)
    (G : Type u) [Group G] [Fintype G] :
    ResidualQ2Statement G := by
  sorry

end PsiQ2
