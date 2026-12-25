import PsiQ2.Audit.ObligationAuditBrief97
import PsiQ2.SophieGermain.LowerBound.ChenSmallTermGen

/-!
# The obligation audit, extended to Brief 98

Brief 98 adds the sieve side of Chen's chain for general exponents
(`SophieGermain/LowerBound/ChenParamsGen.lean`, `ChenMainTermsGen.lean`,
`ChenSmallTermGen.lean`). The conditional headlines list `linearSieve_obligation` and
`siegelWalfisz_obligation` as premises; their `_proved` forms, the admissibility
instances, `two_chenMarginGen_eq` and `bracket8_ge` have none. `#obligation_audit_through98`
runs the unchanged audit (`runObligationAudit`) over the lists of Briefs 68–98.

`scripts/obligation_audit.lean` runs that command, and `check.sh` compares its output
with `PsiQ2/OBLIGATIONS_baseline.txt`. The file contains programs that read the
environment and print; it proves nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- Headline theorems added in Brief 98. -/
def headlineTheoremsBrief98 : List Name :=
  [``PsiQ2.ChenParamsGen.admissible_eight,
    ``PsiQ2.ChenParamsGen.admissible_tenth,
    ``PsiQ2.ChenMainTermsGen.chenMainGen_lower,
    ``PsiQ2.ChenMainTermsGen.chenMainGen_lower_proved,
    ``PsiQ2.ChenMainTermsGen.chenMain8_lower,
    ``PsiQ2.ChenMainTermsGen.chenMain8_lower_proved,
    ``PsiQ2.ChenMainTermsGen.chenMainGen_tenth,
    ``PsiQ2.ChenSmallTermGen.chenSmallGen_upper,
    ``PsiQ2.ChenSmallTermGen.chenSmallGen_upper_proved,
    ``PsiQ2.ChenSmallTermGen.chenSmall8_upper,
    ``PsiQ2.ChenSmallTermGen.chenSmall8_upper_proved,
    ``PsiQ2.ChenSmallTermGen.chenSmallGen_tenth,
    ``PsiQ2.ChenSmallTermGen.chenMainSmallGen_combined,
    ``PsiQ2.ChenSmallTermGen.chenMainSmallGen_combined_proved,
    ``PsiQ2.ChenSmallTermGen.chenMainSmall8_combined,
    ``PsiQ2.ChenSmallTermGen.chenMainSmall8_combined_proved,
    ``PsiQ2.ChenSmallTermGen.chenMainSmallGen_tenth,
    ``PsiQ2.ChenSmallTermGen.two_chenMarginGen_eq,
    ``PsiQ2.ChenSmallTermGen.bracket8_ge]

/-- The audit over the headline theorems of Briefs 68–98. -/
elab "#obligation_audit_through98" : command =>
  runObligationAudit (headlineTheorems ++ headlineTheoremsLater ++ headlineTheoremsBrief70 ++
    headlineTheoremsBrief71 ++ headlineTheoremsBrief72 ++ headlineTheoremsBrief73 ++
    headlineTheoremsBrief74 ++ headlineTheoremsBrief75 ++ headlineTheoremsBrief76 ++
    headlineTheoremsBrief77 ++ headlineTheoremsBrief78 ++ headlineTheoremsBrief79 ++
    headlineTheoremsBrief80 ++ headlineTheoremsBrief81 ++ headlineTheoremsBrief82 ++
    headlineTheoremsBrief83 ++ headlineTheoremsBrief84 ++ headlineTheoremsBrief85 ++
    headlineTheoremsBrief86 ++ headlineTheoremsBrief87 ++ headlineTheoremsBrief88 ++
    headlineTheoremsBrief89 ++ headlineTheoremsBrief90 ++ headlineTheoremsBrief91 ++
    headlineTheoremsBrief93 ++ headlineTheoremsBrief94 ++ headlineTheoremsBrief95 ++
    headlineTheoremsBrief97 ++ headlineTheoremsBrief98)

end PsiQ2.ObligationAudit
