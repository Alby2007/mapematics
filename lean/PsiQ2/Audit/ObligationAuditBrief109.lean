import PsiQ2.Audit.ObligationAuditBrief108
import PsiQ2.SophieGermain.LowerBound.ChenAssemblyL

/-!
# The obligation audit, extended to Brief 109

Brief 109 generalises the switched sieve to every `α` and to the diagonal `β = α`
(`SophieGermain/LowerBound/SwitchedSieveGenL.lean`, `ChenDiagonal.lean`), parametrises the margin
by the `S₁` level (`ChenMarginLevel.lean`) and assembles the Chen count with the `S₁` lower bound
as an input (`ChenAssemblyL.lean`). Every declaration except `chenCount311_lower_of_margin` is
unconditional or takes only the proved `linearSieve_obligation` and `siegelWalfisz_obligation`.
`chenCount311_lower_of_margin` takes the open `wellFactorableLevel_obligation` as an explicit
premise and an explicit margin hypothesis that this brief does not verify; nothing here proves
`H` and nothing asserts a count at `X^{3/11}`. `#obligation_audit_through109` runs the unchanged
audit (`runObligationAudit`) over the lists of Briefs 68-109.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- Headline theorems added in Brief 109. -/
def headlineTheoremsBrief109 : List Name :=
  [``PsiQ2.SwitchedSieveGenL.V1_ratio_tendsto_all,
    ``PsiQ2.SwitchedSieveGenL.V1_ratio_tendsto_gen_viaAll,
    ``PsiQ2.SwitchedSieveGenL.switched_upper_normalisedGenL,
    ``PsiQ2.SwitchedSieveGenL.box_mem_one_genL,
    ``PsiQ2.SwitchedSieveGenL.switchedWGen_one_geL,
    ``PsiQ2.SwitchedSieveGenL.switchedTGen_one_upperL,
    ``PsiQ2.SwitchedSieveGenL.switchedSumGenL_upper,
    ``PsiQ2.SwitchedSieveGenL.switchedSumGen_upper_viaL,
    ``PsiQ2.ChenDiagonal.S2Gen_diag,
    ``PsiQ2.ChenDiagonal.chenTriplesSmall_diag,
    ``PsiQ2.ChenDiagonal.switchedTGen_zero_diag,
    ``PsiQ2.ChenDiagonal.dyadicExcGen_diag,
    ``PsiQ2.ChenDiagonal.dyadicWeightedGen_ge_diag,
    ``PsiQ2.ChenDiagonal.NS_lt_zGen_mul_yGen_cube_diag,
    ``PsiQ2.ChenDiagonal.diag_count_le,
    ``PsiQ2.ChenMarginLevel.le_chenMarginGenL_iff,
    ``PsiQ2.ChenMarginLevel.le_chenMarginDiagL_iff,
    ``PsiQ2.ChenMarginLevel.chenMarginGenL_level,
    ``PsiQ2.ChenMarginLevel.integral_diag,
    ``PsiQ2.ChenMarginLevel.chenDelta1Gen_diag,
    ``PsiQ2.ChenMarginLevel.chenMarginGenL_diag,
    ``PsiQ2.ChenMarginLevel.chenMarginDiagL_level,
    ``PsiQ2.ChenAssemblyL.dyadicWeightedGen_ge_abstract,
    ``PsiQ2.ChenAssemblyL.dyadicWeightedGenL_ge_quant,
    ``PsiQ2.ChenAssemblyL.chenCountGenL_lower_of,
    ``PsiQ2.ChenAssemblyL.chenCountGen_lower_of_viaL,
    ``PsiQ2.ChenAssemblyL.chenCount8_lower_of_viaL,
    ``PsiQ2.ChenAssemblyL.dyadicWeightedGenDiagL_ge_quant,
    ``PsiQ2.ChenAssemblyL.chenCountDiagL_lower_of,
    ``PsiQ2.ChenAssemblyL.chenCount311_lower_of_margin]

elab "#obligation_audit_through109" : command =>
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
    headlineTheoremsBrief109)

end PsiQ2.ObligationAudit
