import PsiQ2.Audit.ObligationAuditBrief91
import PsiQ2.SanityChen

/-!
# The obligation audit, extended to Brief 93

Brief 92 added no declarations. Brief 93 adds the quantitative Chen endpoint
(`SophieGermain/LowerBound/ChenCount.lean`) and its sanity checks
(`PsiQ2/SanityChen.lean`). The conditional positivity `dyadicWeighted_ge_quant` keeps
its three obligations as premises; every other new headline has no premises.
`#obligation_audit_through93` runs the unchanged audit (`runObligationAudit`) over
the lists of Briefs 68–93.

`scripts/obligation_audit.lean` runs that command, and `check.sh` compares its output
with `PsiQ2/OBLIGATIONS_baseline.txt`. The file contains programs that read the
environment and print; it proves nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- Headline theorems added in Brief 93. -/
def headlineTheoremsBrief93 : List Name :=
  [``PsiQ2.ChenCount.dyadicWeighted_ge_quant, ``PsiQ2.ChenCount.dyadicWeighted_ge_quant_proved,
    ``PsiQ2.ChenCount.dyadicWeighted_sub_exc_le, ``PsiQ2.ChenCount.chenCountRough_le_chenCount,
    ``PsiQ2.ChenCount.chenCount_lower, ``PsiQ2.ChenCount.chenCount_lower_plain, ``PsiQ2.ChenCount.chenCountUpTo_lower,
    ``PsiQ2.ChenCount.chenCountUpTo_lower_exists, ``PsiQ2.ChenCount.exists_prime_almostPrime_two_mul_add_one_of_chenCount,
    ``PsiQ2.ChenCount.sanity_chenCount_set_10, ``PsiQ2.ChenCount.sanity_chenCount_10,
    ``PsiQ2.ChenCount.sanity_rpow_tenth_10_le_two, ``PsiQ2.ChenCount.sanity_chenCountRough_10]

/-- The audit over the headline theorems of Briefs 68–93. -/
elab "#obligation_audit_through93" : command =>
  runObligationAudit (headlineTheorems ++ headlineTheoremsLater ++ headlineTheoremsBrief70 ++
    headlineTheoremsBrief71 ++ headlineTheoremsBrief72 ++ headlineTheoremsBrief73 ++
    headlineTheoremsBrief74 ++ headlineTheoremsBrief75 ++ headlineTheoremsBrief76 ++
    headlineTheoremsBrief77 ++ headlineTheoremsBrief78 ++ headlineTheoremsBrief79 ++
    headlineTheoremsBrief80 ++ headlineTheoremsBrief81 ++ headlineTheoremsBrief82 ++
    headlineTheoremsBrief83 ++ headlineTheoremsBrief84 ++ headlineTheoremsBrief85 ++
    headlineTheoremsBrief86 ++ headlineTheoremsBrief87 ++ headlineTheoremsBrief88 ++
    headlineTheoremsBrief89 ++ headlineTheoremsBrief90 ++ headlineTheoremsBrief91 ++
    headlineTheoremsBrief93)

end PsiQ2.ObligationAudit
