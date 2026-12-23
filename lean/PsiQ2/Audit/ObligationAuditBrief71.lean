import PsiQ2.Audit.ObligationAuditRun
import PsiQ2.SophieGermain.LowerBound.ChenDistribution

/-!
# The obligation audit, extended to Brief 71

`headlineTheoremsBrief70` and `#obligation_audit_through70` are pinned by Brief 70's
fingerprint. Brief 71's headlines are listed here, and `#obligation_audit_through71`
runs the unchanged audit (`runObligationAudit`) over the lists of Briefs 68–71.

`scripts/obligation_audit.lean` runs that command, and `check.sh` compares its output
with `PsiQ2/OBLIGATIONS_baseline.txt`. The file contains programs that read the
environment and print; it proves nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- Headline theorems added in Brief 71: Bombieri–Vinogradov for the Chen sequence and
its divisor-weighted form from Siegel–Walfisz, the three Chen distribution obligations
reduced to Siegel–Walfisz, and the Chen chain re-anchored at Siegel–Walfisz (still
conditional on `almostPrimeDistribution_obligation`, `nonConcentration_obligation` and
`chenL3MissingSpan`). -/
def headlineTheoremsBrief71 : List Name :=
  [``PsiQ2.ChenDistribution.chenRemainder_sum_le_of_siegelWalfisz,
   ``PsiQ2.ChenDistribution.divisorWeighted_remainder_le_of_siegelWalfisz,
   ``PsiQ2.ChenDistribution.wellFactorableBV_of_siegelWalfisz,
   ``PsiQ2.ChenDistribution.typeI_of_siegelWalfisz,
   ``PsiQ2.ChenDistribution.typeII_of_siegelWalfisz,
   ``PsiQ2.ChenDistribution.chenDistributionInputs_of_siegelWalfisz,
   ``PsiQ2.ChenDistribution.exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz_and_gap]

/-- The audit over the headline theorems of Briefs 68, 69, 70 and 71. -/
elab "#obligation_audit_through71" : command =>
  runObligationAudit (headlineTheorems ++ headlineTheoremsLater ++ headlineTheoremsBrief70 ++
    headlineTheoremsBrief71)

end PsiQ2.ObligationAudit
