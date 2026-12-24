import PsiQ2.Audit.ObligationAuditBrief83
import PsiQ2.Analytic.PerronDirichlet
import PsiQ2.Analytic.RectangleResidue
import PsiQ2.Analytic.PerronPsiChi

/-!
# The obligation audit, extended to Brief 84

`headlineTheoremsBrief83` and `#obligation_audit_through83` are pinned by Brief 83's
fingerprint. Brief 84's headlines (Perron's formula for Dirichlet series, the rectangle
residue lemma and its parts, and Perron's formula for `ψ(x, χ)`) are listed here, and
`#obligation_audit_through84` runs the unchanged audit (`runObligationAudit`) over the
lists of Briefs 68–84. All of them are unconditional, so each should show no premises;
no obligation changes status (`siegelWalfisz_obligation` stays open).

`scripts/obligation_audit.lean` runs that command, and `check.sh` compares its output
with `PsiQ2/OBLIGATIONS_baseline.txt`. The file contains programs that read the
environment and print; it proves nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- Headline theorems added in Brief 84, all with no premises. -/
def headlineTheoremsBrief84 : List Name :=
  [``PsiQ2.perronDirichlet, ``PsiQ2.rectBoundary_inv_sub, ``PsiQ2.rectBoundary_pow_inv_sub,
    ``PsiQ2.rectBoundary_residue, ``PsiQ2.rectBoundary_shift,
    ``PsiQ2.perron_boundary_inv_of_rectBoundary, ``PsiQ2.perronPsiChi]

/-- The audit over the headline theorems of Briefs 68–84. -/
elab "#obligation_audit_through84" : command =>
  runObligationAudit (headlineTheorems ++ headlineTheoremsLater ++ headlineTheoremsBrief70 ++
    headlineTheoremsBrief71 ++ headlineTheoremsBrief72 ++ headlineTheoremsBrief73 ++
    headlineTheoremsBrief74 ++ headlineTheoremsBrief75 ++ headlineTheoremsBrief76 ++
    headlineTheoremsBrief77 ++ headlineTheoremsBrief78 ++ headlineTheoremsBrief79 ++
    headlineTheoremsBrief80 ++ headlineTheoremsBrief81 ++ headlineTheoremsBrief82 ++
    headlineTheoremsBrief83 ++ headlineTheoremsBrief84)

end PsiQ2.ObligationAudit
