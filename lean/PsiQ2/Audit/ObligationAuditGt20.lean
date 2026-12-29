import PsiQ2.Audit.ObligationAuditGt19
import PsiQ2.Fitting.PsiFitUnconditional

/-!
# The obligation audit, extended to gt-brief-20

gt-brief-20's endpoints are listed here. None of them assumes a named
hypothesis. In particular `PsiQ2.Classification`, which two theorems of
gt-brief-19 assume, is not a premise of any of them. This module reuses the
gt-brief-12 runner.

`scripts/obligation_audit.lean` runs `#obligation_audit_gt20`, and
`check.sh` compares its output with `PsiQ2/OBLIGATIONS_baseline.txt`. The
file contains programs that read the environment and print; it proves
nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- The headline theorems of gt-brief-20: the coset bound for a solvable normal
subgroup, Propositions A and B, and the theorem on `ψ′(G) ≥ 67/301` with its
equality case. All are unconditional. -/
def headlineTheoremsGt20 : List Name :=
  [``PsiQ2.Fitting.sum_fiber_le_of_isSolvable,
   ``PsiQ2.isSolvable_of_cyclic_index_le_eleven,
   ``PsiQ2.exists_surjective_perm_four,
   ``PsiQ2.metanilpotent_of_lt_psi,
   ``PsiQ2.mulEquiv_perm_four_prod_of_le_psi]

/-- The audit over the headline theorems of Briefs 68–80, gt-brief-02,
gt-brief-03, gt-brief-04, gt-brief-05, gt-brief-07, gt-brief-12, gt-brief-14,
gt-brief-15, gt-brief-16, gt-brief-17, gt-brief-18, gt-brief-19 and
gt-brief-20. -/
elab "#obligation_audit_gt20" : command =>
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
    headlineTheoremsGt19 ++ headlineTheoremsGt20)

end PsiQ2.ObligationAudit
