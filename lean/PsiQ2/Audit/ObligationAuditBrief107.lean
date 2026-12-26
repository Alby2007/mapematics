import PsiQ2.Audit.ObligationAuditBrief105
import PsiQ2.SophieGermain.LowerBound.IwaniecSieve

/-!
# The obligation audit, extended to Brief 107

Brief 107 compares the main terms of Iwaniec's boxed Rosser weights with Rosser's `F(s)` and
`f(s)` (`SophieGermain/LowerBound/IwaniecMain.lean`) and combines them with Brief 105's sieve
inequalities and bilinear remainder (`SophieGermain/LowerBound/IwaniecSieve.lean`). All its
headlines are unconditional and have no premises; the dimension hypothesis on `δ` is a premise
of the statements themselves, not an obligation, and no remainder is bounded (the open
`wellFactorableLevel_obligation` is not used). `#obligation_audit_through107` runs the unchanged
audit (`runObligationAudit`) over the lists of Briefs 68–107.

`scripts/obligation_audit.lean` runs that command, and `check.sh` compares its output
with `PsiQ2/OBLIGATIONS_baseline.txt`. The file contains programs that read the
environment and print; it proves nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- Headline theorems added in Brief 107. -/
def headlineTheoremsBrief107 : List Name :=
  [``PsiQ2.IwaniecMain.boxLam_upper_le,
    ``PsiQ2.IwaniecMain.boxLam_lower_ge,
    ``PsiQ2.IwaniecMain.shell_window_sum_le,
    ``PsiQ2.IwaniecMain.shell_mass_le,
    ``PsiQ2.IwaniecMain.boxUpperMain_abstract,
    ``PsiQ2.IwaniecMain.boxLowerMain_abstract,
    ``PsiQ2.IwaniecMain.boxUpperMain_le,
    ``PsiQ2.IwaniecMain.boxLowerMain_ge,
    ``PsiQ2.IwaniecMain.boxMainError_small,
    ``PsiQ2.IwaniecSieve.iwaniecSieve_upper,
    ``PsiQ2.IwaniecSieve.iwaniecSieve_lower]

elab "#obligation_audit_through107" : command =>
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
    headlineTheoremsBrief107)

end PsiQ2.ObligationAudit
