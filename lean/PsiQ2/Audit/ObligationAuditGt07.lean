import PsiQ2.Audit.ObligationAuditGt05
import PsiQ2.General.Thm9Assembly

/-!
# The obligation audit, extended to gt-brief-07

gt-brief-07's four headlines — Theorem 3 of arXiv:1610.03669, Theorem 1 of
arXiv:1610.03669 (the `7/11` theorem), Proposition 2 (attainment), and the
unscoped Theorem-9 assembly — are listed here, and `#obligation_audit_gt07`
runs the unchanged audit (`runObligationAudit`) over the lists of Briefs
68–80, gt-brief-02, gt-brief-03, gt-brief-04, gt-brief-05, and gt-brief-07.

`scripts/obligation_audit.lean` runs that command, and `check.sh` compares
its output with `PsiQ2/OBLIGATIONS_baseline.txt`.  The file contains
programs that read the environment and print; it proves nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- The headline theorems of gt-brief-07: Theorem 3, Theorem 1 (the `7/11`
theorem), Proposition 2 (attainment) of arXiv:1610.03669, and the unscoped
Theorem-9 inequality — all unconditional, assuming no named hypothesis and
no other premise.  With `thm9Statement_proved` the general `Thm9Statement`
flips from open to proved: the `q = 2` case is discharged by the `7/11`
theorem at `hlmF 2 = 7/11`. -/
def headlineTheoremsGt07 : List Name :=
  [``PsiQ2.hlm711_theorem3,
    ``PsiQ2.hlm711_theorem1,
    ``PsiQ2.hlm711_proposition2,
    ``PsiQ2.thm9Statement_proved]

/-- The audit over the headline theorems of Briefs 68–80, gt-brief-02,
gt-brief-03, gt-brief-04, gt-brief-05, and gt-brief-07. -/
elab "#obligation_audit_gt07" : command =>
  runObligationAudit (headlineTheorems ++ headlineTheoremsLater ++ headlineTheoremsBrief70 ++
    headlineTheoremsBrief71 ++ headlineTheoremsBrief72 ++ headlineTheoremsBrief73 ++
    headlineTheoremsBrief74 ++ headlineTheoremsBrief75 ++ headlineTheoremsBrief76 ++
    headlineTheoremsBrief77 ++ headlineTheoremsBrief78 ++ headlineTheoremsBrief79 ++
    headlineTheoremsBrief80 ++ headlineTheoremsGt02 ++ headlineTheoremsGt03 ++
    headlineTheoremsGt04 ++ headlineTheoremsGt05 ++ headlineTheoremsGt07)

end PsiQ2.ObligationAudit
