import PsiQ2.GeneralQ.FrontierV5

/-!
# The general-`q` bound, proved

`GeneralQ/Main.lean` defines `GeneralQConjecture q` and describes it as a
conjecture statement that is not a theorem.  That file is unchanged history:
the statement is now proved here, for every odd prime `q` (GT Brief 14).
Unconditional: the maximal configuration value exists by `exists_configMax`,
and `generalQ_sharp` bounds `ψ′` by it.
-/

namespace PsiQ2

universe u

/-- `GeneralQConjecture q` holds for every odd prime `q`: there is a largest
configuration value, and it bounds `psiRatio` on the general-`q` scope. -/
theorem generalQConjecture_holds (q : ℕ) (hq : q.Prime) (h3 : 3 ≤ q) :
    GeneralQConjecture.{u} q := by
  obtain ⟨c, hc⟩ := exists_configMax hq (by omega)
  refine ⟨c, hc, fun G _ _ hG => ?_⟩
  obtain ⟨hodd, hmin, hq2, hnn⟩ := hG
  exact (generalQ_sharp q hq h3 c hc G hodd hmin hq2 hnn).1

end PsiQ2
