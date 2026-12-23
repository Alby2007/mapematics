import PsiQ2.Audit.ObligationAuditBrief78
import PsiQ2.SophieGermain.LowerBound.LinearSieveFF

/-!
# The obligation audit, extended to Brief 79

`headlineTheoremsBrief78` and `#obligation_audit_through78` are pinned by Brief 78's
fingerprint. Brief 79's headlines are listed here, and `#obligation_audit_through79`
runs the unchanged audit (`runObligationAudit`) over the lists of Briefs 68–79.

`scripts/obligation_audit.lean` runs that command, and `check.sh` compares its output
with `PsiQ2/OBLIGATIONS_baseline.txt`. The file contains programs that read the
environment and print; it proves nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- Headline theorems added in Brief 79: summability and continuity of the series `𝔽`
and `𝕗` (C1), the three identities of the integral system (C2), the limits (C3) and
`𝕗(2) = 0` with its corollaries (C4). All are unconditional and assume no named
hypothesis; they are the third stage of the proof of `linearSieve_obligation`, which
stays open. -/
def headlineTheoremsBrief79 : List Name :=
  [``PsiQ2.LinearSieveFF.summable_fn_odd,
   ``PsiQ2.LinearSieveFF.summable_fn_even,
   ``PsiQ2.LinearSieveFF.FF_continuousOn,
   ``PsiQ2.LinearSieveFF.ff_continuousOn,
   ``PsiQ2.LinearSieveFF.abs_FF_sub_one_le,
   ``PsiQ2.LinearSieveFF.abs_ff_sub_one_le,
   ``PsiQ2.LinearSieveFF.mul_FF_eq_Aconst,
   ``PsiQ2.LinearSieveFF.mul_FF_eq_integral,
   ``PsiQ2.LinearSieveFF.mul_ff_eq_integral,
   ``PsiQ2.LinearSieveFF.tendsto_sq_mul_FF_sub_one,
   ``PsiQ2.LinearSieveFF.tendsto_sq_mul_ff_sub_one,
   ``PsiQ2.LinearSieveFF.ff_two_eq_zero,
   ``PsiQ2.LinearSieveFF.mul_ff_eq_integral_of_two,
   ``PsiQ2.LinearSieveFF.ff_continuousOn_Ioi]

/-- The audit over the headline theorems of Briefs 68–79. -/
elab "#obligation_audit_through79" : command =>
  runObligationAudit (headlineTheorems ++ headlineTheoremsLater ++ headlineTheoremsBrief70 ++
    headlineTheoremsBrief71 ++ headlineTheoremsBrief72 ++ headlineTheoremsBrief73 ++
    headlineTheoremsBrief74 ++ headlineTheoremsBrief75 ++ headlineTheoremsBrief76 ++
    headlineTheoremsBrief77 ++ headlineTheoremsBrief78 ++ headlineTheoremsBrief79)

end PsiQ2.ObligationAudit
