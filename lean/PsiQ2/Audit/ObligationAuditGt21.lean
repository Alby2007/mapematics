import PsiQ2.Audit.ObligationAuditGt20
import PsiQ2.Quandle.ClassSize

/-!
# The obligation audit, extended to gt-brief-21

gt-brief-21's endpoints on finite connected quandles are listed here.
`connected_quandle_bound`, `quandle_theorem` and `class_bound` are
**conditional**: they assume `LiebeckSaxlHypothesis`, `WhistonHypothesis`,
`PrimitiveCheckHypothesis` and `SymAltCheckHypothesis` (and, for the last two,
`ClassSizeClaim`, which `h4c` proves). `h4c` and `simple_structure` assume no
named hypothesis. This module reuses the gt-brief-12 runner.

`scripts/obligation_audit.lean` runs `#obligation_audit_gt21`, and
`check.sh` compares its output with `PsiQ2/OBLIGATIONS_baseline.txt`. The
file contains programs that read the environment and print; it proves
nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- The headline theorems of gt-brief-21. -/
def headlineTheoremsGt21 : List Name :=
  [``PsiQ2.Quandle.connected_quandle_bound,
   ``PsiQ2.Quandle.quandle_theorem,
   ``PsiQ2.Quandle.class_bound,
   ``PsiQ2.Quandle.h4c,
   ``PsiQ2.Quandle.simple_structure]

/-- The audit over the headline theorems of the earlier briefs and gt-brief-21. -/
elab "#obligation_audit_gt21" : command =>
  runObligationAuditGt12 (headlineTheorems ++ headlineTheoremsLater ++
    headlineTheoremsBrief70 ++ headlineTheoremsBrief71 ++
    headlineTheoremsBrief72 ++ headlineTheoremsBrief73 ++
    headlineTheoremsBrief74 ++ headlineTheoremsBrief75 ++
    headlineTheoremsBrief76 ++ headlineTheoremsBrief77 ++
    headlineTheoremsBrief78 ++ headlineTheoremsBrief79 ++
    headlineTheoremsBrief80 ++ headlineTheoremsGt02 ++ headlineTheoremsGt03 ++
    headlineTheoremsGt04 ++ headlineTheoremsGt05 ++ headlineTheoremsGt07 ++
    headlineTheoremsGt12 ++ headlineTheoremsGt14 ++ headlineTheoremsGt15 ++
    headlineTheoremsGt16 ++ headlineTheoremsGt17 ++ headlineTheoremsGt18 ++
    headlineTheoremsGt19 ++ headlineTheoremsGt20 ++
    headlineTheoremsGt21)

end PsiQ2.ObligationAudit
