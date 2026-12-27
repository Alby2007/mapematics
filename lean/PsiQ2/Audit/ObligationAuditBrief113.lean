import PsiQ2.Audit.ObligationAuditBrief112
import PsiQ2.SophieGermain.LowerBound.WellFactorableWeights
import PsiQ2.SophieGermain.LowerBound.WellFactorableWeightsChain
import PsiQ2.SophieGermain.LowerBound.ChenCount311WF

/-!
# The obligation audit, extended to Brief 113

Brief 113 adds `wellFactorableWeights_obligation` (the well-factorable-weights form `H₂` of the
distribution hypothesis, open at `29/50`), shows `H₁ ⇒ H₂` and `H₂` for `θ ⩽ 1/2`
(`WellFactorableWeights.lean`), shows the pieces of the sieve's presifted lower remainder are well
factorable weights (`WellFactorableWeightsChain.lean`), and re-derives the `3/11` count from `H₂`
(`ChenCount311WF.lean`). The counts take the open `wellFactorableWeights_obligation (29/50)` as an
explicit premise; nothing here proves it, and the `3/11` count is not unconditional.
`#obligation_audit_through113` runs the unchanged audit (`runObligationAudit`) over the lists of
Briefs 68-113.

**Reading the machine status of the new hypothesis.** `wellFactorableWeights_of_bounded` concludes
it from `wellFactorableLevelBounded_obligation θ`, and `wellFactorableWeights_of_le_half` under the
side condition `θ ⩽ 1/2`, so the derived status reads "reduced": that records the reduction and
the side condition, not a proof at `29/50`.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- Headline theorems added in Brief 113. -/
def headlineTheoremsBrief113 : List Name :=
  [``PsiQ2.wellFactorableWeights_of_bounded,
    ``PsiQ2.wellFactorableWeights_of_le_half,
    ``PsiQ2.WellFactorableWeightsChain.piece_wf,
    ``PsiQ2.WellFactorableWeightsChain.presift_remainder_le_wf,
    ``PsiQ2.ChenCount311WF.chenMainGenWFW_lower,
    ``PsiQ2.ChenCount311WF.chenMain311WFW_lower,
    ``PsiQ2.ChenCount311WF.chenCount311_lower_of_margin_wf,
    ``PsiQ2.ChenCount311WF.chenCount311_lower_of_wf,
    ``PsiQ2.ChenCount311WF.chenCount311_lower_of_wf_omega]

elab "#obligation_audit_through113" : command =>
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
    headlineTheoremsBrief110 ++
    headlineTheoremsBrief112 ++
    headlineTheoremsBrief113)

end PsiQ2.ObligationAudit
