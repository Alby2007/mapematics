import PsiQ2.Audit.ObligationAuditGt04
import PsiQ2.General.HLMCorollaryB

/-!
# The obligation audit, extended to gt-brief-05

gt-brief-05's two headlines — Theorem A part (2) at `q > 3`, the inequality
half, and Corollary B's inequality content — are listed here, and
`#obligation_audit_gt05` runs the unchanged audit (`runObligationAudit`)
over the lists of Briefs 68–80, gt-brief-02, gt-brief-03, gt-brief-04, and
gt-brief-05.

`scripts/obligation_audit.lean` runs that command, and `check.sh` compares
its output with `PsiQ2/OBLIGATIONS_baseline.txt`.  The file contains
programs that read the environment and print; it proves nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- The headline theorems of gt-brief-05: Theorem A part (2) at `q > 3`, the
inequality half, and Corollary B's inequality content — both unconditional,
assuming no named hypothesis and no other premise. -/
def headlineTheoremsGt05 : List Name :=
  [``PsiQ2.hlmTheoremAQGt3IneqStatement_proved,
    ``PsiQ2.hlmCorollaryBIneqStatement_proved]

/-- The audit over the headline theorems of Briefs 68–80, gt-brief-02,
gt-brief-03, gt-brief-04, and gt-brief-05. -/
elab "#obligation_audit_gt05" : command =>
  runObligationAudit (headlineTheorems ++ headlineTheoremsLater ++ headlineTheoremsBrief70 ++
    headlineTheoremsBrief71 ++ headlineTheoremsBrief72 ++ headlineTheoremsBrief73 ++
    headlineTheoremsBrief74 ++ headlineTheoremsBrief75 ++ headlineTheoremsBrief76 ++
    headlineTheoremsBrief77 ++ headlineTheoremsBrief78 ++ headlineTheoremsBrief79 ++
    headlineTheoremsBrief80 ++ headlineTheoremsGt02 ++ headlineTheoremsGt03 ++
    headlineTheoremsGt04 ++ headlineTheoremsGt05)

end PsiQ2.ObligationAudit
