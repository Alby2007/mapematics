import PsiQ2.Audit.ObligationAuditBrief107
import PsiQ2.SophieGermain.LowerBound.ChenMainTermsWF

/-!
# The obligation audit, extended to Brief 108

Brief 108 applies Iwaniec's boxed sieve to `{2p + 1}` with the primes below `w` removed
(`SophieGermain/LowerBound/IwaniecInstance.lean`) and assembles the conditional main term
(`SophieGermain/LowerBound/ChenMainTermsWF.lean`). The coefficient algebra, the remainder
identity, the dimension hypothesis on the large primes, the length arithmetic and
`wf_pointwise` are unconditional (no premises). `chenMainGenWF_lower` and `chenMain311WF_lower`
take the open `wellFactorableLevel_obligation` as an explicit premise; nothing here proves it, and
nothing is a count. `#obligation_audit_through108` runs the unchanged audit
(`runObligationAudit`) over the lists of Briefs 68-108.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- Headline theorems added in Brief 108. -/
def headlineTheoremsBrief108 : List Name :=
  [``PsiQ2.IwaniecInstance.shiftCoef_iwaniecCoeff,
    ``PsiQ2.IwaniecInstance.bilinear_shift,
    ``PsiQ2.IwaniecInstance.remainder_presift,
    ``PsiQ2.IwaniecInstance.presift_remainder_eq,
    ``PsiQ2.IwaniecInstance.hdim_large_inst,
    ``PsiQ2.IwaniecInstance.presift_sieve_lower,
    ``PsiQ2.IwaniecInstance.exists_split_exponents,
    ``PsiQ2.IwaniecInstance.eventually_lengths,
    ``PsiQ2.IwaniecInstance.presift_remainder_le,
    ``PsiQ2.IwaniecInstance.eventually_rem_small,
    ``PsiQ2.ChenMainTermsWF.wf_pointwise,
    ``PsiQ2.ChenMainTermsWF.chenMainGenWF_lower,
    ``PsiQ2.ChenMainTermsWF.chenMain311WF_lower]

elab "#obligation_audit_through108" : command =>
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
    headlineTheoremsBrief108)

end PsiQ2.ObligationAudit
