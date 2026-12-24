import PsiQ2.Audit.ObligationAuditBrief82
import PsiQ2.SophieGermain.LowerBound.GaussSumNorm

/-!
# The obligation audit, extended to Brief 83

`headlineTheoremsBrief82` and `#obligation_audit_through82` are pinned by Brief 82's
fingerprint. Brief 83's one headline, `gaussSumNormPrimitive_proved`, is listed here, and
`#obligation_audit_through83` runs the unchanged audit (`runObligationAudit`) over the
lists of Briefs 68–83.

Importing `GaussSumNorm.lean` puts `gaussSumNormPrimitive_proved` into the environment, so
the audit's machine-derived status of `gaussSumNormPrimitive_obligation` is `proved`.

`scripts/obligation_audit.lean` runs that command, and `check.sh` compares its output
with `PsiQ2/OBLIGATIONS_baseline.txt`. The file contains programs that read the
environment and print; it proves nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- Headline theorems added in Brief 83: the Gauss-sum norm for primitive characters, with
no premises. -/
def headlineTheoremsBrief83 : List Name :=
  [``PsiQ2.gaussSumNormPrimitive_proved]

/-- The audit over the headline theorems of Briefs 68–83. -/
elab "#obligation_audit_through83" : command =>
  runObligationAudit (headlineTheorems ++ headlineTheoremsLater ++ headlineTheoremsBrief70 ++
    headlineTheoremsBrief71 ++ headlineTheoremsBrief72 ++ headlineTheoremsBrief73 ++
    headlineTheoremsBrief74 ++ headlineTheoremsBrief75 ++ headlineTheoremsBrief76 ++
    headlineTheoremsBrief77 ++ headlineTheoremsBrief78 ++ headlineTheoremsBrief79 ++
    headlineTheoremsBrief80 ++ headlineTheoremsBrief81 ++ headlineTheoremsBrief82 ++
    headlineTheoremsBrief83)

end PsiQ2.ObligationAudit
