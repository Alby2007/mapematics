import PsiQ2.Audit.ObligationAuditBrief74
import PsiQ2.SophieGermain.LowerBound.SwitchedDistribution
import PsiQ2.SophieGermain.LowerBound.SwitchedMass
import PsiQ2.SophieGermain.LowerBound.SwitchedSieve
import PsiQ2.SophieGermain.LowerBound.ChenDyadic

/-!
# The obligation audit, extended to Brief 75

`headlineTheoremsBrief74` and `#obligation_audit_through74` are pinned by Brief 74's
fingerprint. Brief 75's headlines are listed here, and `#obligation_audit_through75`
runs the unchanged audit (`runObligationAudit`) over the lists of Briefs 68–75. Importing
`SwitchedDistribution.lean` adds `switchedDistribution_obligation` to the inventory.

`scripts/obligation_audit.lean` runs that command, and `check.sh` compares its output
with `PsiQ2/OBLIGATIONS_baseline.txt`. The file contains programs that read the
environment and print; it proves nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- Headline theorems added in Brief 75. The switched mass bounds assume
`siegelWalfisz_obligation`; the switched upper bounds, the positivity and the `P₂`
endpoint for `2p + 1` assume `linearSieve_obligation`, `siegelWalfisz_obligation` and
`switchedDistribution_obligation`; the margin with the explicit densities, the
decomposition inequality and the exceptions bound assume nothing. The endpoint is the
analogue of Chen's theorem for `2p + 1`, a known result formalised, and is not about
Sophie Germain primes. -/
def headlineTheoremsBrief75 : List Name :=
  [``PsiQ2.SwitchedMass.switchedMass_le,
   ``PsiQ2.SwitchedMass.switchedW_ge,
   ``PsiQ2.SwitchedSieve.switched_upper,
   ``PsiQ2.SwitchedSieve.switched_upper_normalised,
   ``PsiQ2.ChenDyadic.chenMarginD_ge,
   ``PsiQ2.ChenDyadic.dyadicWeighted_ge,
   ``PsiQ2.ChenDyadic.card_dyadicExc_le,
   ``PsiQ2.ChenDyadic.dyadic_positive,
   ``PsiQ2.ChenDyadic.exists_prime_almostPrime_two_mul_add_one_of_linearSieve]

/-- The audit over the headline theorems of Briefs 68–75. -/
elab "#obligation_audit_through75" : command =>
  runObligationAudit (headlineTheorems ++ headlineTheoremsLater ++ headlineTheoremsBrief70 ++
    headlineTheoremsBrief71 ++ headlineTheoremsBrief72 ++ headlineTheoremsBrief73 ++
    headlineTheoremsBrief74 ++ headlineTheoremsBrief75)

end PsiQ2.ObligationAudit
