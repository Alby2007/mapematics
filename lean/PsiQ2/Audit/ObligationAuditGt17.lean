import PsiQ2.Audit.ObligationAuditGt16
import PsiQ2.GeneralQ.ThresholdAttained
import PsiQ2.GeneralQ.ThresholdThree

/-!
# The obligation audit, extended to gt-brief-17

gt-brief-17's endpoints are listed here. They introduce no named hypothesis,
so this module reuses the gt-brief-12 runner unchanged and only lengthens the
list of headline theorems.

`scripts/obligation_audit.lean` runs `#obligation_audit_gt17`, and
`check.sh` compares its output with `PsiQ2/OBLIGATIONS_baseline.txt`. The
file contains programs that read the environment and print; it proves
nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- The headline theorems of gt-brief-17: the supersolvability threshold for
solvable groups of odd order, for every smallest prime divisor. -/
def headlineTheoremsGt17 : List Name :=
  [``PsiQ2.exists_isThresholdMax,
   ``PsiQ2.supersolvable_threshold,
   ``PsiQ2.isSupersolvable_of_threshold_lt,
   ``PsiQ2.exists_threshold_attained,
   ``PsiQ2.isThresholdMax_three,
   ``PsiQ2.supersolvable_threshold_three]

/-- The audit over the headline theorems of Briefs 68–80, gt-brief-02,
gt-brief-03, gt-brief-04, gt-brief-05, gt-brief-07, gt-brief-12, gt-brief-14,
gt-brief-15, gt-brief-16 and gt-brief-17. -/
elab "#obligation_audit_gt17" : command =>
  runObligationAuditGt12 (headlineTheorems ++ headlineTheoremsLater ++
    headlineTheoremsBrief70 ++ headlineTheoremsBrief71 ++
    headlineTheoremsBrief72 ++ headlineTheoremsBrief73 ++
    headlineTheoremsBrief74 ++ headlineTheoremsBrief75 ++
    headlineTheoremsBrief76 ++ headlineTheoremsBrief77 ++
    headlineTheoremsBrief78 ++ headlineTheoremsBrief79 ++
    headlineTheoremsBrief80 ++ headlineTheoremsGt02 ++ headlineTheoremsGt03 ++
    headlineTheoremsGt04 ++ headlineTheoremsGt05 ++ headlineTheoremsGt07 ++
    headlineTheoremsGt12 ++ headlineTheoremsGt14 ++ headlineTheoremsGt15 ++
    headlineTheoremsGt16 ++ headlineTheoremsGt17)

end PsiQ2.ObligationAudit
