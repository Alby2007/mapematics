/-
Copyright (c) 2026 the PsiQ2 authors. All rights reserved.

The unscoped Theorem-9 assembly: `thm9Statement_proved`, the inequality of
arXiv:1901.09662 (restated as Theorem 9 of arXiv:1905.12291) for **all**
finite groups — the `minFac` case split, even case through the `7/11`
theorem of arXiv:1610.03669 at `hlmF 2 = 7/11`, odd case the frozen
odd-order endpoint.  This discharges the track's last honesty gap.
-/
import PsiQ2.General.HLM711Theorem1
import PsiQ2.General.HLMOddDescent

namespace PsiQ2

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

/-- The unscoped Theorem 9 inequality for all finite groups: the `minFac` case
split, even case through the `7/11` theorem at `hlmF 2 = 7/11`, odd case the
frozen odd-order endpoint verbatim. -/
theorem thm9Statement_proved : Thm9Statement := by
  intro H hGrp hFin hnc
  by_cases h2dvd : 2 ∣ Fintype.card H
  · have hmf2 : (Fintype.card H).minFac = 2 := (Nat.minFac_eq_two_iff _).mpr h2dvd
    rw [hmf2]
    have h7 : psiRatio H ≤ 7 / 11 := hlm711_theorem1 hnc
    have heq : hlmF ((2 : ℕ) : ℚ) = 7 / 11 := by
      show hlmF (2 : ℚ) = 7 / 11
      exact hlmF_two
    rw [heq]
    exact h7
  · exact thm9StatementOdd_proved hnc h2dvd

end PsiQ2
