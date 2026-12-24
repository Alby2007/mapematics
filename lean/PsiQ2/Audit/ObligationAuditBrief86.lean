import PsiQ2.Audit.ObligationAuditBrief85
import PsiQ2.Analytic.LandauLemma
import PsiQ2.Analytic.LFunctionZeros

/-!
# The obligation audit, extended to Brief 86

`headlineTheoremsBrief85` and `#obligation_audit_through85` are pinned by Brief 85's
fingerprint. Brief 86's headlines (the derivative form of Borel–Carathéodory, Landau's lemma
and its zero count, and for Dirichlet `L`-functions B3, B4, the `η = 1/10` case of B4 and B5,
Lemma 12.2) are listed here, and `#obligation_audit_through86` runs the unchanged audit
(`runObligationAudit`) over the lists of Briefs 68–86. All of them are unconditional, so each
should show no premises; no obligation changes status (`siegelWalfisz_obligation` stays
open).

`scripts/obligation_audit.lean` runs that command, and `check.sh` compares its output
with `PsiQ2/OBLIGATIONS_baseline.txt`. The file contains programs that read the
environment and print; it proves nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- Headline theorems added in Brief 86, all with no premises. -/
def headlineTheoremsBrief86 : List Name :=
  [``PsiQ2.borelCaratheodory_deriv, ``PsiQ2.landau_lemma, ``PsiQ2.landau_zero_count,
    ``PsiQ2.lzero_count, ``PsiQ2.lzero_logDeriv, ``PsiQ2.lzero_logDeriv_tenth,
    ``PsiQ2.lemma12_2]

/-- The audit over the headline theorems of Briefs 68–86. -/
elab "#obligation_audit_through86" : command =>
  runObligationAudit (headlineTheorems ++ headlineTheoremsLater ++ headlineTheoremsBrief70 ++
    headlineTheoremsBrief71 ++ headlineTheoremsBrief72 ++ headlineTheoremsBrief73 ++
    headlineTheoremsBrief74 ++ headlineTheoremsBrief75 ++ headlineTheoremsBrief76 ++
    headlineTheoremsBrief77 ++ headlineTheoremsBrief78 ++ headlineTheoremsBrief79 ++
    headlineTheoremsBrief80 ++ headlineTheoremsBrief81 ++ headlineTheoremsBrief82 ++
    headlineTheoremsBrief83 ++ headlineTheoremsBrief84 ++ headlineTheoremsBrief85 ++
    headlineTheoremsBrief86)

end PsiQ2.ObligationAudit
