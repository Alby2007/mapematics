import PsiQ2.Audit.ObligationAuditBrief95
import PsiQ2.SophieGermain.LowerBound.ChenMargin8

/-!
# The obligation audit, extended to Brief 97

Brief 97 adds Chen's margin for general exponents
(`SophieGermain/LowerBound/ChenMarginGeneral.lean`) and the comparison at `α = 1/8`
(`SophieGermain/LowerBound/ChenMargin8.lean`). Every new headline is unconditional: an
identity or inequality between explicit real functions, with no premises. Brief 96 added
no Lean. `#obligation_audit_through97` runs the unchanged audit (`runObligationAudit`)
over the lists of Briefs 68–97.

`scripts/obligation_audit.lean` runs that command, and `check.sh` compares its output
with `PsiQ2/OBLIGATIONS_baseline.txt`. The file contains programs that read the
environment and print; it proves nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- Headline theorems added in Brief 97. -/
def headlineTheoremsBrief97 : List Name :=
  [``PsiQ2.ChenMarginGeneral.chenMarginGen_tenth,
    ``PsiQ2.ChenMarginGeneral.chenMarginGen_chain,
    ``PsiQ2.ChenMarginGeneral.chenMarginGen_tenth_ge,
    ``PsiQ2.ChenMarginGeneral.switched_coeff_eq,
    ``PsiQ2.ChenMarginGeneral.chenDelta1Gen_eq,
    ``PsiQ2.ChenMarginGeneral.chenDelta2Gen_eq,
    ``PsiQ2.ChenMargin8.chen8G_integral_eq,
    ``PsiQ2.ChenMargin8.chen8D1_integral_le,
    ``PsiQ2.ChenMargin8.chen8D2_integral_le,
    ``PsiQ2.ChenMargin8.chenMargin8_ge,
    ``PsiQ2.ChenMargin8.chenMargin8_pos]

/-- The audit over the headline theorems of Briefs 68–97. -/
elab "#obligation_audit_through97" : command =>
  runObligationAudit (headlineTheorems ++ headlineTheoremsLater ++ headlineTheoremsBrief70 ++
    headlineTheoremsBrief71 ++ headlineTheoremsBrief72 ++ headlineTheoremsBrief73 ++
    headlineTheoremsBrief74 ++ headlineTheoremsBrief75 ++ headlineTheoremsBrief76 ++
    headlineTheoremsBrief77 ++ headlineTheoremsBrief78 ++ headlineTheoremsBrief79 ++
    headlineTheoremsBrief80 ++ headlineTheoremsBrief81 ++ headlineTheoremsBrief82 ++
    headlineTheoremsBrief83 ++ headlineTheoremsBrief84 ++ headlineTheoremsBrief85 ++
    headlineTheoremsBrief86 ++ headlineTheoremsBrief87 ++ headlineTheoremsBrief88 ++
    headlineTheoremsBrief89 ++ headlineTheoremsBrief90 ++ headlineTheoremsBrief91 ++
    headlineTheoremsBrief93 ++ headlineTheoremsBrief94 ++ headlineTheoremsBrief95 ++
    headlineTheoremsBrief97)

end PsiQ2.ObligationAudit
