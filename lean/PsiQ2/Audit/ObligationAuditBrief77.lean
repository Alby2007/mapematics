import PsiQ2.Audit.ObligationAuditBrief76
import PsiQ2.SophieGermain.LowerBound.RosserWeights

/-!
# The obligation audit, extended to Brief 77

`headlineTheoremsBrief76` and `#obligation_audit_through76` are pinned by Brief 76's
fingerprint. Brief 77's headlines are listed here, and `#obligation_audit_through77`
runs the unchanged audit (`runObligationAudit`) over the lists of Briefs 68–77.

`scripts/obligation_audit.lean` runs that command, and `check.sh` compares its output
with `PsiQ2/OBLIGATIONS_baseline.txt`. The file contains programs that read the
environment and print; it proves nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- Headline theorems added in Brief 77: Rosser's weights at `β = 2`, their sandwich
property, their size and support, and the reduction of the sifted sum to the weighted
main terms `G±`. All are unconditional and assume no named hypothesis; they are the
first stage of the proof of `linearSieve_obligation`, which stays open. -/
def headlineTheoremsBrief77 : List Name :=
  [``PsiQ2.RosserWeights.rosserLower_sandwich,
   ``PsiQ2.RosserWeights.rosserUpper_sandwich,
   ``PsiQ2.RosserWeights.abs_rosserLam_le,
   ``PsiQ2.RosserWeights.rosserUpper_support,
   ``PsiQ2.RosserWeights.rosserLower_support,
   ``PsiQ2.RosserWeights.siftedSum_le_rosser,
   ``PsiQ2.RosserWeights.siftedSum_ge_rosser]

/-- The audit over the headline theorems of Briefs 68–77. -/
elab "#obligation_audit_through77" : command =>
  runObligationAudit (headlineTheorems ++ headlineTheoremsLater ++ headlineTheoremsBrief70 ++
    headlineTheoremsBrief71 ++ headlineTheoremsBrief72 ++ headlineTheoremsBrief73 ++
    headlineTheoremsBrief74 ++ headlineTheoremsBrief75 ++ headlineTheoremsBrief76 ++
    headlineTheoremsBrief77)

end PsiQ2.ObligationAudit
