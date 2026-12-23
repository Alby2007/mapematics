import PsiQ2.Audit.ObligationAuditBrief72
import PsiQ2.SophieGermain.LowerBound.ChenMargin

/-!
# The obligation audit, extended to Brief 73

`headlineTheoremsBrief72` and `#obligation_audit_through72` are pinned by Brief 72's
fingerprint. Brief 73's headlines are listed here, and `#obligation_audit_through73`
runs the unchanged audit (`runObligationAudit`) over the lists of Briefs 68–73.

`scripts/obligation_audit.lean` runs that command, and `check.sh` compares its output
with `PsiQ2/OBLIGATIONS_baseline.txt`. The file contains programs that read the
environment and print; it proves nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- Headline theorems added in Brief 73: Chen's constant comparison
`M(1/1000) ⩾ 1/100` and its corollaries, the single-integral forms of `δ₁` and `δ₂`,
and the consistency of the closed forms with the sieve-function system. All
unconditional; none is a statement about primes. -/
def headlineTheoremsBrief73 : List Name :=
  [``PsiQ2.ChenMargin.chenMargin_ge,
   ``PsiQ2.ChenMargin.chenMargin_pos,
   ``PsiQ2.ChenMargin.chenMargin_unnormalised_pos,
   ``PsiQ2.ChenMargin.chenDelta1_eq,
   ``PsiQ2.ChenMargin.chenDelta2_eq,
   ``PsiQ2.ChenMargin.mul_sieveF0_of_mem,
   ``PsiQ2.ChenMargin.mul_sieveSmallF0_of_mem,
   ``PsiQ2.ChenMargin.hasDerivAt_mul_sieveF0,
   ``PsiQ2.ChenMargin.hasDerivAt_mul_sieveSmallF0]

/-- The audit over the headline theorems of Briefs 68–73. -/
elab "#obligation_audit_through73" : command =>
  runObligationAudit (headlineTheorems ++ headlineTheoremsLater ++ headlineTheoremsBrief70 ++
    headlineTheoremsBrief71 ++ headlineTheoremsBrief72 ++ headlineTheoremsBrief73)

end PsiQ2.ObligationAudit
