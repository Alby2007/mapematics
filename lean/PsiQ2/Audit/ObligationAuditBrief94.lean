import PsiQ2.Audit.ObligationAuditBrief93
import PsiQ2.SanityChenExp

/-!
# The obligation audit, extended to Brief 94

Brief 94 adds the count with factor size `X^{51/500}`
(`SophieGermain/LowerBound/ChenCountExponent.lean`) and its sanity check
(`PsiQ2/SanityChenExp.lean`). The conditional forms `card_smallFactorSet_upper`,
`dyadicWeighted_ge_XV` and `chenCountExp_lower_of` keep their obligations as premises; every
other new headline has no premises. `#obligation_audit_through94` runs the unchanged audit
(`runObligationAudit`) over the lists of Briefs 68–94.

`scripts/obligation_audit.lean` runs that command, and `check.sh` compares its output
with `PsiQ2/OBLIGATIONS_baseline.txt`. The file contains programs that read the
environment and print; it proves nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- Headline theorems added in Brief 94. -/
def headlineTheoremsBrief94 : List Name :=
  [``PsiQ2.ChenCountExponent.sieveF0_le_third,
    ``PsiQ2.ChenCountExponent.card_smallFactorSet_upper,
    ``PsiQ2.ChenCountExponent.dyadicWeighted_ge_XV,
    ``PsiQ2.ChenCountExponent.chenCountExp_le_chenCountRough,
    ``PsiQ2.ChenCountExponent.dyadicWeighted_sub_le_exp,
    ``PsiQ2.ChenCountExponent.chenCountExp_lower_of,
    ``PsiQ2.ChenCountExponent.chenCountExp_lower,
    ``PsiQ2.ChenCountExponent.chenCountRough_lower_of_exp,
    ``PsiQ2.ChenCountExponent.sanity_rpow_exp_10_le_two,
    ``PsiQ2.ChenCountExponent.sanity_chenCountExp_10]

/-- The audit over the headline theorems of Briefs 68–94. -/
elab "#obligation_audit_through94" : command =>
  runObligationAudit (headlineTheorems ++ headlineTheoremsLater ++ headlineTheoremsBrief70 ++
    headlineTheoremsBrief71 ++ headlineTheoremsBrief72 ++ headlineTheoremsBrief73 ++
    headlineTheoremsBrief74 ++ headlineTheoremsBrief75 ++ headlineTheoremsBrief76 ++
    headlineTheoremsBrief77 ++ headlineTheoremsBrief78 ++ headlineTheoremsBrief79 ++
    headlineTheoremsBrief80 ++ headlineTheoremsBrief81 ++ headlineTheoremsBrief82 ++
    headlineTheoremsBrief83 ++ headlineTheoremsBrief84 ++ headlineTheoremsBrief85 ++
    headlineTheoremsBrief86 ++ headlineTheoremsBrief87 ++ headlineTheoremsBrief88 ++
    headlineTheoremsBrief89 ++ headlineTheoremsBrief90 ++ headlineTheoremsBrief91 ++
    headlineTheoremsBrief93 ++ headlineTheoremsBrief94)

end PsiQ2.ObligationAudit
