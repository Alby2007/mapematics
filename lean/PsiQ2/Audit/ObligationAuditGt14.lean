import PsiQ2.Audit.ObligationAuditGt12
import PsiQ2.GeneralQ.ConsistencyV5
import PsiQ2.GeneralQ.ConjectureV5

/-!
# The obligation audit, extended to gt-brief-14

gt-brief-14's endpoints are listed here. They introduce no named hypothesis,
so this module reuses the gt-brief-12 runner unchanged and only lengthens the
list of headline theorems.

`scripts/obligation_audit.lean` runs `#obligation_audit_gt14`, and
`check.sh` compares its output with `PsiQ2/OBLIGATIONS_baseline.txt`. The
file contains programs that read the environment and print; it proves
nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- The headline theorems of gt-brief-14: the sharp theorem for every odd
prime `q`, its agreement with `main_sharp` at `q = 3`, and the proof of
`GeneralQConjecture`. -/
def headlineTheoremsGt14 : List Name :=
  [``PsiQ2.generalQ_sharp,
   ``PsiQ2.generalQ_sharp_three,
   ``PsiQ2.generalQConjecture_holds]

/-- The audit over the headline theorems of Briefs 68–80, gt-brief-02,
gt-brief-03, gt-brief-04, gt-brief-05, gt-brief-07, gt-brief-12 and
gt-brief-14. -/
elab "#obligation_audit_gt14" : command =>
  runObligationAuditGt12 (headlineTheorems ++ headlineTheoremsLater ++
    headlineTheoremsBrief70 ++ headlineTheoremsBrief71 ++
    headlineTheoremsBrief72 ++ headlineTheoremsBrief73 ++
    headlineTheoremsBrief74 ++ headlineTheoremsBrief75 ++
    headlineTheoremsBrief76 ++ headlineTheoremsBrief77 ++
    headlineTheoremsBrief78 ++ headlineTheoremsBrief79 ++
    headlineTheoremsBrief80 ++ headlineTheoremsGt02 ++ headlineTheoremsGt03 ++
    headlineTheoremsGt04 ++ headlineTheoremsGt05 ++ headlineTheoremsGt07 ++
    headlineTheoremsGt12 ++ headlineTheoremsGt14)

end PsiQ2.ObligationAudit
