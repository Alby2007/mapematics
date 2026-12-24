import PsiQ2.Audit.ObligationAuditBrief84
import PsiQ2.Analytic.LFunctionBounds
import PsiQ2.Analytic.LFunctionRightHalf

/-!
# The obligation audit, extended to Brief 85

`headlineTheoremsBrief84` and `#obligation_audit_through84` are pinned by Brief 84's
fingerprint. Brief 85's headlines (the character-sum bound, the continuation `Lps` and its
identification with `LFunction` on `Re s > 0`, the three uniform upper bounds, and the four
facts on `Re s > 1`) are listed here, and `#obligation_audit_through85` runs the unchanged
audit (`runObligationAudit`) over the lists of Briefs 68–85. All of them are unconditional,
so each should show no premises; no obligation changes status (`siegelWalfisz_obligation`
stays open).

`scripts/obligation_audit.lean` runs that command, and `check.sh` compares its output
with `PsiQ2/OBLIGATIONS_baseline.txt`. The file contains programs that read the
environment and print; it proves nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- Headline theorems added in Brief 85, all with no premises. -/
def headlineTheoremsBrief85 : List Name :=
  [``PsiQ2.charSum_norm_le, ``PsiQ2.differentiableOn_Lps, ``PsiQ2.LFunction_eq_Lps,
    ``PsiQ2.LFunction_norm_le_nonprincipal, ``PsiQ2.sub_one_mul_riemannZeta_norm_le,
    ``PsiQ2.sub_one_mul_LFunction_one_norm_le, ``PsiQ2.LFunction_norm_ge_right,
    ``PsiQ2.LFunction_norm_le_right, ``PsiQ2.logDeriv_LFunction_norm_le,
    ``PsiQ2.vmSum_eq, ``PsiQ2.vmSum_le_pole, ``PsiQ2.neg_logDeriv_riemannZeta_le]

/-- The audit over the headline theorems of Briefs 68–85. -/
elab "#obligation_audit_through85" : command =>
  runObligationAudit (headlineTheorems ++ headlineTheoremsLater ++ headlineTheoremsBrief70 ++
    headlineTheoremsBrief71 ++ headlineTheoremsBrief72 ++ headlineTheoremsBrief73 ++
    headlineTheoremsBrief74 ++ headlineTheoremsBrief75 ++ headlineTheoremsBrief76 ++
    headlineTheoremsBrief77 ++ headlineTheoremsBrief78 ++ headlineTheoremsBrief79 ++
    headlineTheoremsBrief80 ++ headlineTheoremsBrief81 ++ headlineTheoremsBrief82 ++
    headlineTheoremsBrief83 ++ headlineTheoremsBrief84 ++ headlineTheoremsBrief85)

end PsiQ2.ObligationAudit
