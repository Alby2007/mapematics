import PsiQ2.Audit.ObligationAuditGt02
import PsiQ2.General.HLMPropositionE

/-!
# The obligation audit, extended to gt-brief-03

gt-brief-03's single headline — the `q = 3` case of HLM Theorem A part (1),
both halves — is listed here, and `#obligation_audit_gt03` runs the unchanged
audit (`runObligationAudit`) over the lists of Briefs 68–80, gt-brief-02, and
gt-brief-03.

`scripts/obligation_audit.lean` runs that command, and `check.sh` compares its
output with `PsiQ2/OBLIGATIONS_baseline.txt`.  The file contains programs that
read the environment and print; it proves nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- The headline theorem of gt-brief-03: Theorem A part (1) of
Herzog–Longobardi–Maj at `q = 3`, both halves — unconditional, assuming no
named hypothesis and no other premise. -/
def headlineTheoremsGt03 : List Name :=
  [``PsiQ2.hlmTheoremAQ3Statement_proved]

/-- The audit over the headline theorems of Briefs 68–80, gt-brief-02, and
gt-brief-03. -/
elab "#obligation_audit_gt03" : command =>
  runObligationAudit (headlineTheorems ++ headlineTheoremsLater ++ headlineTheoremsBrief70 ++
    headlineTheoremsBrief71 ++ headlineTheoremsBrief72 ++ headlineTheoremsBrief73 ++
    headlineTheoremsBrief74 ++ headlineTheoremsBrief75 ++ headlineTheoremsBrief76 ++
    headlineTheoremsBrief77 ++ headlineTheoremsBrief78 ++ headlineTheoremsBrief79 ++
    headlineTheoremsBrief80 ++ headlineTheoremsGt02 ++ headlineTheoremsGt03)

end PsiQ2.ObligationAudit
