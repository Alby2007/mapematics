import PsiQ2.Audit.ObligationAuditBrief75
import PsiQ2.SophieGermain.LowerBound.ConvolutionBV
import PsiQ2.SophieGermain.LowerBound.SwitchedBV

/-!
# The obligation audit, extended to Brief 76

`headlineTheoremsBrief75` and `#obligation_audit_through75` are pinned by Brief 75's
fingerprint. Brief 76's headlines are listed here, and `#obligation_audit_through76`
runs the unchanged audit (`runObligationAudit`) over the lists of Briefs 68–76.

`scripts/obligation_audit.lean` runs that command, and `check.sh` compares its output
with `PsiQ2/OBLIGATIONS_baseline.txt`. The file contains programs that read the
environment and print; it proves nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- Headline theorems added in Brief 76. The window-convolution Bombieri–Vinogradov
bound assumes nothing (its small-conductor input is an ordinary hypothesis); the prime
character-sum bound and `switchedDistribution_of_siegelWalfisz` assume
`siegelWalfisz_obligation`; the endpoint for `2p + 1` assumes `linearSieve_obligation`
and `siegelWalfisz_obligation`. The endpoint is the analogue of Chen's theorem for
`2p + 1`, a known result formalised, and is not about Sophie Germain primes. -/
def headlineTheoremsBrief76 : List Name :=
  [``PsiQ2.ConvolutionBV.sum_norm_apDiscrepancy_windowConv_le,
   ``PsiQ2.SwitchedBV.primeCharSum_small_of_siegelWalfisz,
   ``PsiQ2.SwitchedBV.switchedA_eq_conv,
   ``PsiQ2.switchedDistribution_of_siegelWalfisz,
   ``PsiQ2.exists_prime_almostPrime_two_mul_add_one_of_linearSieve_and_siegelWalfisz]

/-- The audit over the headline theorems of Briefs 68–76. -/
elab "#obligation_audit_through76" : command =>
  runObligationAudit (headlineTheorems ++ headlineTheoremsLater ++ headlineTheoremsBrief70 ++
    headlineTheoremsBrief71 ++ headlineTheoremsBrief72 ++ headlineTheoremsBrief73 ++
    headlineTheoremsBrief74 ++ headlineTheoremsBrief75 ++ headlineTheoremsBrief76)

end PsiQ2.ObligationAudit
