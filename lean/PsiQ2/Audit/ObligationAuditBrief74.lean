import PsiQ2.Audit.ObligationAuditBrief73
import PsiQ2.SophieGermain.LowerBound.LinearSieve
import PsiQ2.SophieGermain.LowerBound.MertensPowerRange
import PsiQ2.SophieGermain.LowerBound.ChenMainTerms
import PsiQ2.SophieGermain.LowerBound.ChenSmallTerm

/-!
# The obligation audit, extended to Brief 74

`headlineTheoremsBrief73` and `#obligation_audit_through73` are pinned by Brief 73's
fingerprint. Brief 74's headlines are listed here, and `#obligation_audit_through74`
runs the unchanged audit (`runObligationAudit`) over the lists of Briefs 68–74. Importing
`LinearSieve.lean` adds `linearSieve_obligation` to the inventory.

`scripts/obligation_audit.lean` runs that command, and `check.sh` compares its output
with `PsiQ2/OBLIGATIONS_baseline.txt`. The file contains programs that read the
environment and print; it proves nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- Headline theorems added in Brief 74. The main term `chenMain_lower`, the small-prime
correction `chenSmall_upper` and their combination `chenMainSmall_combined` assume
`linearSieve_obligation` and `siegelWalfisz_obligation`; the non-vacuity witness, the
Mertens and power-range lemmas, the Riemann sum and `two_chenMargin_eq` assume nothing.
None is a positive Chen-weighted count. -/
def headlineTheoremsBrief74 : List Name :=
  [``PsiQ2.LinearSieve.linearSieveHyp_nonvacuous,
   ``PsiQ2.MertensPowerRange.sum_prime_reciprocal_Ioc_ge,
   ``PsiQ2.MertensPowerRange.sum_primesRange_inv_pred_bounds,
   ``PsiQ2.MertensPowerRange.V1_ratio_tendsto,
   ``PsiQ2.MertensPowerRange.V1_ratio_tendsto_chen,
   ``PsiQ2.ChenMainTerms.chenMain_lower,
   ``PsiQ2.ChenSmallTerm.riemann_upper,
   ``PsiQ2.ChenSmallTerm.chenSmall_upper,
   ``PsiQ2.ChenSmallTerm.two_chenMargin_eq,
   ``PsiQ2.ChenSmallTerm.chenMainSmall_combined]

/-- The audit over the headline theorems of Briefs 68–74. -/
elab "#obligation_audit_through74" : command =>
  runObligationAudit (headlineTheorems ++ headlineTheoremsLater ++ headlineTheoremsBrief70 ++
    headlineTheoremsBrief71 ++ headlineTheoremsBrief72 ++ headlineTheoremsBrief73 ++
    headlineTheoremsBrief74)

end PsiQ2.ObligationAudit
