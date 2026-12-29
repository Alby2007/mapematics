import PsiQ2.Audit.ObligationAuditBrief80
import PsiQ2.General.HLMOddDescent

/-!
# The obligation audit, extended to gt-brief-02

`headlineTheoremsBrief80` and `#obligation_audit_through80` are pinned by Brief 80's
fingerprint.  gt-brief-02's single headline — the odd-order Herzog–Longobardi–Maj
second-maximal inequality — is listed here, and `#obligation_audit_gt02` runs the
unchanged audit (`runObligationAudit`) over the lists of Briefs 68–80 and gt-brief-02.

`scripts/obligation_audit.lean` runs that command, and `check.sh` compares its output
with `PsiQ2/OBLIGATIONS_baseline.txt`. The file contains programs that read the
environment and print; it proves nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- The headline theorem of gt-brief-02: the odd-order form of the
Herzog–Longobardi–Maj second-maximal inequality.  Unconditional — it assumes no named
hypothesis and no other premise — so `Thm9StatementOdd` becomes `proved` while the
general `Thm9Statement` (which includes the unformalized `q = 2` case) stays open. -/
def headlineTheoremsGt02 : List Name :=
  [``PsiQ2.thm9StatementOdd_proved]

/-- The audit over the headline theorems of Briefs 68–80 and gt-brief-02. -/
elab "#obligation_audit_gt02" : command =>
  runObligationAudit (headlineTheorems ++ headlineTheoremsLater ++ headlineTheoremsBrief70 ++
    headlineTheoremsBrief71 ++ headlineTheoremsBrief72 ++ headlineTheoremsBrief73 ++
    headlineTheoremsBrief74 ++ headlineTheoremsBrief75 ++ headlineTheoremsBrief76 ++
    headlineTheoremsBrief77 ++ headlineTheoremsBrief78 ++ headlineTheoremsBrief79 ++
    headlineTheoremsBrief80 ++ headlineTheoremsGt02)

end PsiQ2.ObligationAudit
