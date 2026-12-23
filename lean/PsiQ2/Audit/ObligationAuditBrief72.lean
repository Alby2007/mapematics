import PsiQ2.Audit.ObligationAuditBrief71
import PsiQ2.SophieGermain.LowerBound.NonConcentration
import PsiQ2.SophieGermain.LowerBound.ChenPositiveCount

/-!
# The obligation audit, extended to Brief 72

`headlineTheoremsBrief71` and `#obligation_audit_through71` are pinned by Brief 71's
fingerprint. Brief 72's headlines are listed here, and `#obligation_audit_through72`
runs the unchanged audit (`runObligationAudit`) over the lists of Briefs 68–72.

`scripts/obligation_audit.lean` runs that command, and `check.sh` compares its output
with `PsiQ2/OBLIGATIONS_baseline.txt`. The file contains programs that read the
environment and print; it proves nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- Headline theorems added in Brief 72: `nonConcentration_obligation` proved outright
(the registered instance is degenerate), the Chen chain with three hypotheses, the
dimension condition for `1/(p − 1)`, the fundamental lemma (unconditional), and the
positive count and `Ω(2p + 1) ⩽ 7`, both conditional on `siegelWalfisz_obligation`. -/
def headlineTheoremsBrief72 : List Name :=
  [``PsiQ2.NonConcentration.nonConcentration_obligation_holds,
   ``PsiQ2.NonConcentration.exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz_and_switched,
   ``PsiQ2.MertensTwoSided.prod_inv_one_sub_le,
   ``PsiQ2.FundamentalLemma.fundamental_lemma_lower,
   ``PsiQ2.ChenPositiveCount.chenType_positiveCount_of_siegelWalfisz,
   ``PsiQ2.ChenPositiveCount.exists_prime_omega_two_mul_add_one_le_seven_of_siegelWalfisz]

/-- The audit over the headline theorems of Briefs 68–72. -/
elab "#obligation_audit_through72" : command =>
  runObligationAudit (headlineTheorems ++ headlineTheoremsLater ++ headlineTheoremsBrief70 ++
    headlineTheoremsBrief71 ++ headlineTheoremsBrief72)

end PsiQ2.ObligationAudit
