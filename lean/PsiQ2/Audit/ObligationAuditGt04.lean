import PsiQ2.Audit.ObligationAuditGt03
import PsiQ2.General.HLMCorollary2

/-!
# The obligation audit, extended to gt-brief-04

gt-brief-04's single headline — Corollary 2 of the project paper, both halves —
is listed here, and `#obligation_audit_gt04` runs the unchanged audit
(`runObligationAudit`) over the lists of Briefs 68–80, gt-brief-02, gt-brief-03,
and gt-brief-04.

`scripts/obligation_audit.lean` runs that command, and `check.sh` compares its
output with `PsiQ2/OBLIGATIONS_baseline.txt`.  The file contains programs that
read the environment and print; it proves nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- The headline theorem of gt-brief-04: Corollary 2 of the project paper, both
halves — unconditional, assuming no named hypothesis and no other premise. -/
def headlineTheoremsGt04 : List Name :=
  [``PsiQ2.hlmCorollary2Statement_proved]

/-- The audit over the headline theorems of Briefs 68–80, gt-brief-02,
gt-brief-03, and gt-brief-04. -/
elab "#obligation_audit_gt04" : command =>
  runObligationAudit (headlineTheorems ++ headlineTheoremsLater ++ headlineTheoremsBrief70 ++
    headlineTheoremsBrief71 ++ headlineTheoremsBrief72 ++ headlineTheoremsBrief73 ++
    headlineTheoremsBrief74 ++ headlineTheoremsBrief75 ++ headlineTheoremsBrief76 ++
    headlineTheoremsBrief77 ++ headlineTheoremsBrief78 ++ headlineTheoremsBrief79 ++
    headlineTheoremsBrief80 ++ headlineTheoremsGt02 ++ headlineTheoremsGt03 ++
    headlineTheoremsGt04)

end PsiQ2.ObligationAudit
