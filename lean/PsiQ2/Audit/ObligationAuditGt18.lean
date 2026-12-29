import PsiQ2.Audit.ObligationAuditGt17
import PsiQ2.GeneralQ.ThresholdTwoMinusOne

/-!
# The obligation audit, extended to gt-brief-18

gt-brief-18's endpoints are listed here. They introduce no named hypothesis,
so this module reuses the gt-brief-12 runner unchanged and only lengthens the
list of headline theorems.

`scripts/obligation_audit.lean` runs `#obligation_audit_gt18`, and
`check.sh` compares its output with `PsiQ2/OBLIGATIONS_baseline.txt`. The
file contains programs that read the environment and print; it proves
nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- The headline theorems of gt-brief-18: the supersolvability threshold when
`2q - 1` is prime. -/
def headlineTheoremsGt18 : List Name :=
  [``PsiQ2.thresholdVal_lt_of_ne_two_mul_sub_one,
   ``PsiQ2.isThresholdMax_two_mul_sub_one,
   ``PsiQ2.supersolvable_threshold_two_mul_sub_one]

/-- The audit over the headline theorems of Briefs 68–80, gt-brief-02,
gt-brief-03, gt-brief-04, gt-brief-05, gt-brief-07, gt-brief-12, gt-brief-14,
gt-brief-15, gt-brief-16, gt-brief-17 and gt-brief-18. -/
elab "#obligation_audit_gt18" : command =>
  runObligationAuditGt12 (headlineTheorems ++ headlineTheoremsLater ++
    headlineTheoremsBrief70 ++ headlineTheoremsBrief71 ++
    headlineTheoremsBrief72 ++ headlineTheoremsBrief73 ++
    headlineTheoremsBrief74 ++ headlineTheoremsBrief75 ++
    headlineTheoremsBrief76 ++ headlineTheoremsBrief77 ++
    headlineTheoremsBrief78 ++ headlineTheoremsBrief79 ++
    headlineTheoremsBrief80 ++ headlineTheoremsGt02 ++ headlineTheoremsGt03 ++
    headlineTheoremsGt04 ++ headlineTheoremsGt05 ++ headlineTheoremsGt07 ++
    headlineTheoremsGt12 ++ headlineTheoremsGt14 ++ headlineTheoremsGt15 ++
    headlineTheoremsGt16 ++ headlineTheoremsGt17 ++ headlineTheoremsGt18)

end PsiQ2.ObligationAudit
