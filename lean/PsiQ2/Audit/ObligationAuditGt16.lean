import PsiQ2.Audit.ObligationAuditGt15
import PsiQ2.GeneralQ.StructureInvSq
import PsiQ2.GeneralQ.SupersolvableInvSq

/-!
# The obligation audit, extended to gt-brief-16

gt-brief-16's endpoints are listed here. They introduce no named hypothesis,
so this module reuses the gt-brief-12 runner unchanged and only lengthens the
list of headline theorems.

`scripts/obligation_audit.lean` runs `#obligation_audit_gt16`, and
`check.sh` compares its output with `PsiQ2/OBLIGATIONS_baseline.txt`. The
file contains programs that read the environment and print; it proves
nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- The headline theorems of gt-brief-16: supersolvability and the structure
theorem for groups of odd order with `1/q² ≤ ψ′(G)`. -/
def headlineTheoremsGt16 : List Name :=
  [``PsiQ2.isSupersolvable_of_inv_sq_le_psiRatio,
   ``PsiQ2.structure_of_inv_sq_le_psiRatio]

/-- The audit over the headline theorems of Briefs 68–80, gt-brief-02,
gt-brief-03, gt-brief-04, gt-brief-05, gt-brief-07, gt-brief-12, gt-brief-14,
gt-brief-15 and gt-brief-16. -/
elab "#obligation_audit_gt16" : command =>
  runObligationAuditGt12 (headlineTheorems ++ headlineTheoremsLater ++
    headlineTheoremsBrief70 ++ headlineTheoremsBrief71 ++
    headlineTheoremsBrief72 ++ headlineTheoremsBrief73 ++
    headlineTheoremsBrief74 ++ headlineTheoremsBrief75 ++
    headlineTheoremsBrief76 ++ headlineTheoremsBrief77 ++
    headlineTheoremsBrief78 ++ headlineTheoremsBrief79 ++
    headlineTheoremsBrief80 ++ headlineTheoremsGt02 ++ headlineTheoremsGt03 ++
    headlineTheoremsGt04 ++ headlineTheoremsGt05 ++ headlineTheoremsGt07 ++
    headlineTheoremsGt12 ++ headlineTheoremsGt14 ++ headlineTheoremsGt15 ++
    headlineTheoremsGt16)

end PsiQ2.ObligationAudit
