import PsiQ2.General.SemidirectIdentities
import PsiQ2.General.Statements

/-!
# The proved form of the (T5) input

`lemma24Statement_proved` — the unconditional proof of `Lemma24Statement` —
was moved here from `General/SemidirectIdentities.lean` in gt-brief-03 so that
the semidirect machinery module no longer depends on the statement registry;
this breaks the import cycle that would otherwise prevent
`General/Statements.lean` from seeing the parametric extremal construction.
The theorem's name, type, and proof term are unchanged.
-/

namespace PsiQ2

universe u

/-- The published-input proposition `Lemma24Statement` itself, now proved
unconditionally at the pinned mathlib revision. -/
theorem lemma24Statement_proved : Lemma24Statement.{u} := by
  intro H _hgr _hfin r hrprime hr2 P F hcase
  exact lemma24_case3_proved (G := H) hrprime hr2 hcase

end PsiQ2
