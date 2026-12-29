import PsiQ2.Audit.ObligationAuditGt18
import PsiQ2.Fitting.PsiFitEquality

/-!
# The obligation audit, extended to gt-brief-19

gt-brief-19's endpoints are listed here. Two of them assume the named hypothesis
`PsiQ2.Classification`. It is a closed `Prop`, so the frozen audit discovers it
without any change, and this module reuses the gt-brief-12 runner.

`scripts/obligation_audit.lean` runs `#obligation_audit_gt19`, and
`check.sh` compares its output with `PsiQ2/OBLIGATIONS_baseline.txt`. The
file contains programs that read the environment and print; it proves
nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- The headline theorems of gt-brief-19: `ψ′(G) > 67/301` and Fitting length at most
two, with the equality case (both conditional on `Classification`), and the two
unconditional facts that show the constant is sharp. -/
def headlineTheoremsGt19 : List Name :=
  [``PsiQ2.metanilpotent_of_psi,
   ``PsiQ2.not_metanilpotent_perm_four_prod,
   ``PsiQ2.psi_perm_four_prod,
   ``PsiQ2.mulEquiv_perm_four_prod_of_psi]

/-- The audit over the headline theorems of Briefs 68–80, gt-brief-02,
gt-brief-03, gt-brief-04, gt-brief-05, gt-brief-07, gt-brief-12, gt-brief-14,
gt-brief-15, gt-brief-16, gt-brief-17, gt-brief-18 and gt-brief-19. -/
elab "#obligation_audit_gt19" : command =>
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
    headlineTheoremsGt19)

end PsiQ2.ObligationAudit
