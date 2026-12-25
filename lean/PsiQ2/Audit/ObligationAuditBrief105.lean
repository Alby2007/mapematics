import PsiQ2.Audit.ObligationAuditBrief102
import PsiQ2.SophieGermain.LowerBound.IwaniecSplit

/-!
# The obligation audit, extended to Brief 105

Brief 105 formalises the combinatorial part of Iwaniec's 1980 boxed Rosser weights
(`SophieGermain/LowerBound/IwaniecWeights.lean`: the grid, the boxed weights, their comparison
with Rosser's weights, the sandwich and the sieve inequalities) and Iwaniec's Lemma 1 with the
bilinear form of the boxed remainder (`SophieGermain/LowerBound/IwaniecSplit.lean`). All its
headlines are unconditional and have no premises; none bounds a remainder, and the open
`wellFactorableLevel_obligation` is not used. Briefs 103 and 104 added no headline.
`#obligation_audit_through105` runs the unchanged audit (`runObligationAudit`) over the lists of
Briefs 68–105.

`scripts/obligation_audit.lean` runs that command, and `check.sh` compares its output
with `PsiQ2/OBLIGATIONS_baseline.txt`. The file contains programs that read the
environment and print; it proves nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- Headline theorems added in Brief 105. -/
def headlineTheoremsBrief105 : List Name :=
  [``PsiQ2.IwaniecWeights.gridPt_boxIdx_le,
    ``PsiQ2.IwaniecWeights.lt_gridPt_boxIdx_succ,
    ``PsiQ2.IwaniecWeights.boxIdx_unique,
    ``PsiQ2.IwaniecWeights.rosserUpper_le_boxLam,
    ``PsiQ2.IwaniecWeights.boxLam_le_rosserLower,
    ``PsiQ2.IwaniecWeights.boxUpper_sandwich,
    ``PsiQ2.IwaniecWeights.boxLower_sandwich,
    ``PsiQ2.IwaniecWeights.siftedSum_le_box,
    ``PsiQ2.IwaniecWeights.siftedSum_ge_box,
    ``PsiQ2.IwaniecSplit.c2_of_admL,
    ``PsiQ2.IwaniecSplit.lemma1_list,
    ``PsiQ2.IwaniecSplit.splitPair_spec,
    ``PsiQ2.IwaniecSplit.regroup,
    ``PsiQ2.IwaniecSplit.card_sigSet_le,
    ``PsiQ2.IwaniecSplit.card_sigSet_lt_exp,
    ``PsiQ2.IwaniecSplit.boxRemainder_eq_sum_bilinear_gen,
    ``PsiQ2.IwaniecSplit.coefA_iwaniecCoeff,
    ``PsiQ2.IwaniecSplit.coefB_iwaniecCoeff,
    ``PsiQ2.IwaniecSplit.boxedRemainder_eq_sum_bilinear,
    ``PsiQ2.IwaniecSplit.boxedRemainderLower_eq_sum_bilinear]

/-- The audit over the headline theorems of Briefs 68–105. -/
elab "#obligation_audit_through105" : command =>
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
    headlineTheoremsBrief100 ++ headlineTheoremsBrief102 ++ headlineTheoremsBrief105)

end PsiQ2.ObligationAudit
