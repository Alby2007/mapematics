import PsiQ2.Audit.ObligationAuditBrief94
import PsiQ2.SanityChenExp2

/-!
# The obligation audit, extended to Brief 95

Brief 95 adds the count with factor size `X^{103/1000}`
(`SophieGermain/LowerBound/ChenCountExponent2.lean`) and its sanity checks
(`PsiQ2/SanityChenExp2.lean`). The conditional forms `card_smallFactorSet2_upper`,
`dyadicWeighted_ge_XV2` and `chenCountExp2_lower_of` keep their obligations as premises;
every other new headline has no premises. `#obligation_audit_through95` runs the unchanged
audit (`runObligationAudit`) over the lists of Briefs 68–95.

`scripts/obligation_audit.lean` runs that command, and `check.sh` compares its output
with `PsiQ2/OBLIGATIONS_baseline.txt`. The file contains programs that read the
environment and print; it proves nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- Headline theorems added in Brief 95. -/
def headlineTheoremsBrief95 : List Name :=
  [``PsiQ2.ChenCountExponent2.nine_piece_cost_le,
    ``PsiQ2.ChenCountExponent2.card_smallFactorSet2_upper,
    ``PsiQ2.ChenCountExponent2.dyadicWeighted_ge_XV2,
    ``PsiQ2.ChenCountExponent2.chenCountExp2_le_chenCountExp,
    ``PsiQ2.ChenCountExponent2.dyadicWeighted_sub_le_exp2,
    ``PsiQ2.ChenCountExponent2.chenCountExp2_lower_of,
    ``PsiQ2.ChenCountExponent2.chenCountExp2_lower,
    ``PsiQ2.ChenCountExponent2.chenCountExp_lower_of_exp2,
    ``PsiQ2.ChenCountExponent2.sanity_rpow_exp2_10_le_two,
    ``PsiQ2.ChenCountExponent2.sanity_chenCountExp2_10,
    ``PsiQ2.ChenCountExponent2.sanity_uniform_bound_too_weak]

/-- The audit over the headline theorems of Briefs 68–95. -/
elab "#obligation_audit_through95" : command =>
  runObligationAudit (headlineTheorems ++ headlineTheoremsLater ++ headlineTheoremsBrief70 ++
    headlineTheoremsBrief71 ++ headlineTheoremsBrief72 ++ headlineTheoremsBrief73 ++
    headlineTheoremsBrief74 ++ headlineTheoremsBrief75 ++ headlineTheoremsBrief76 ++
    headlineTheoremsBrief77 ++ headlineTheoremsBrief78 ++ headlineTheoremsBrief79 ++
    headlineTheoremsBrief80 ++ headlineTheoremsBrief81 ++ headlineTheoremsBrief82 ++
    headlineTheoremsBrief83 ++ headlineTheoremsBrief84 ++ headlineTheoremsBrief85 ++
    headlineTheoremsBrief86 ++ headlineTheoremsBrief87 ++ headlineTheoremsBrief88 ++
    headlineTheoremsBrief89 ++ headlineTheoremsBrief90 ++ headlineTheoremsBrief91 ++
    headlineTheoremsBrief93 ++ headlineTheoremsBrief94 ++ headlineTheoremsBrief95)

end PsiQ2.ObligationAudit
