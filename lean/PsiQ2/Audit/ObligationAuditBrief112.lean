import PsiQ2.Audit.ObligationAuditBrief110
import PsiQ2.SophieGermain.LowerBound.ChenCount311Bounded
import PsiQ2.SophieGermain.LowerBound.WellFactorableHalf

/-!
# The obligation audit, extended to Brief 112

Brief 112 records that the encoded `wellFactorableLevel_obligation` is false for every `θ`
(`wellFactorableLevel_obligation_false`), adds the corrected `wellFactorableLevelBounded_obligation`
(the old body with `ε < θ` added), re-derives the `3/11` count from it
(`ChenCount311Bounded.lean`), and proves the corrected statement at every level `θ ⩽ 1/2`
(`WellFactorableHalf.lean`: a satisfiability witness, not a result at `29/50`). The old
declarations stay, as records of the defect. The two corrected counts take the open
`wellFactorableLevelBounded_obligation (29/50)` as an explicit premise; nothing here proves it,
and the `3/11` count is not unconditional. `#obligation_audit_through112` runs the unchanged
audit (`runObligationAudit`) over the lists of Briefs 68-112.

`wellFactorableLevel_obligation_false` is deliberately **not** a headline: its statement is the
negation of the old obligation, so the closure check would list that obligation as `unjustified`
(it occurs in the statement, not as a premise). Its axioms are checked in `AxiomAudit.lean`, and
the refutation is recorded in `docs/hypothesis_audit.md`.

**Reading the machine status of the new hypothesis.** `wellFactorableLevelBounded_of_le_half`
concludes the hypothesis under the side condition `θ ⩽ 1/2`, so the derived status reads
"reduced" with `other=[LE.le]`: that records the side condition, not a proof at `29/50`.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- Headline theorems added in Brief 112. -/
def headlineTheoremsBrief112 : List Name :=
  [``PsiQ2.wellFactorableLevelBounded_of_le_half,
    ``PsiQ2.ChenCount311Bounded.chenMainGenWF_lower_bounded,
    ``PsiQ2.ChenCount311Bounded.chenMain311WF_lower_bounded,
    ``PsiQ2.ChenCount311Bounded.chenCount311_lower_of_margin_bounded,
    ``PsiQ2.ChenCount311Bounded.chenCount311_lower_of_bounded,
    ``PsiQ2.ChenCount311Bounded.chenCount311_lower_of_bounded_omega]

elab "#obligation_audit_through112" : command =>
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
    headlineTheoremsBrief112)

end PsiQ2.ObligationAudit
