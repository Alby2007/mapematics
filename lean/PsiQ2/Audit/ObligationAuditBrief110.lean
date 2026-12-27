import PsiQ2.Audit.ObligationAuditBrief109
import PsiQ2.SophieGermain.LowerBound.ChenCount311

/-!
# The obligation audit, extended to Brief 110

Brief 110 discharges the two numerical premises of Brief 109's `chenCount311_lower_of_margin`
at `(α, θ₁) = (3/11, 579/1000)` (`SwitchedGrid311.lean`: the `j = 1` density grid, the cover, the
mass bound; `ChenMargin311.lean`: the margin `1/100 ⩽ chenMarginDiagL (3/11) (579/1000) D₁³¹¹`)
and states the count (`ChenCount311.lean`). Every declaration except `chenCount311_lower_of`
and `chenCount311_lower_of_omega` is unconditional (`premises = []`): the grid, the cover,
`switchedMass311_le_proved`, the margin and the chain. The two counts take the open
`wellFactorableLevel_obligation (29/50)` as an explicit premise; nothing here proves `H`, and the
`3/11` count is not unconditional. `#obligation_audit_through110` runs the unchanged audit
(`runObligationAudit`) over the lists of Briefs 68-110.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- Headline theorems added in Brief 110. -/
def headlineTheoremsBrief110 : List Name :=
  [``PsiQ2.SwitchedGrid311.cover311,
    ``PsiQ2.SwitchedGrid311.gridSum311_le,
    ``PsiQ2.SwitchedGrid311.switchedMass311_le,
    ``PsiQ2.SwitchedGrid311.switchedMass311_le_proved,
    ``PsiQ2.ChenMargin311.chenMargin311_ge,
    ``PsiQ2.ChenCount311.chenCount311_lower_of,
    ``PsiQ2.ChenCount311.chenCount311_lower_of_omega,
    ``PsiQ2.ChenCount311.chenCount311_le_chenCount1396,
    ``PsiQ2.ChenCount311.chenCount311_chain]

elab "#obligation_audit_through110" : command =>
  runObligationAudit (headlineTheorems ++ headlineTheoremsLater ++ headlineTheoremsBrief70 ++
    headlineTheoremsBrief71 ++ headlineTheoremsBrief72 ++ headlineTheoremsBrief73 ++
    headlineTheoremsBrief74 ++ headlineTheoremsBrief75 ++ headlineTheoremsBrief76 ++
    headlineTheoremsBrief77 ++ headlineTheoremsBrief78 ++ headlineTheoremsBrief79 ++
    headlineTheoremsBrief80 ++ headlineTheoremsBrief81 ++ headlineTheoremsBrief82 ++
    headlineTheoremsBrief83 ++ headlineTheoremsBrief84 ++ headlineTheoremsBrief85 ++
    headlineTheoremsBrief86 ++ headlineTheoremsBrief87 ++ headlineTheoremsBrief88 ++
    headlineTheoremsBrief89 ++ headlineTheoremsBrief90 ++ headlineTheoremsBrief91 ++
    headlineTheoremsBrief93 ++ headlineTheoremsBrief94 ++ headlineTheoremsBrief95 ++
    headlineTheoremsBrief97 ++ headlineTheoremsBrief98 ++ headlineTheoremsBrief99 ++
    headlineTheoremsBrief100 ++ headlineTheoremsBrief102 ++ headlineTheoremsBrief105 ++
    headlineTheoremsBrief107 ++
    headlineTheoremsBrief108 ++
    headlineTheoremsBrief109 ++
    headlineTheoremsBrief110)

end PsiQ2.ObligationAudit
