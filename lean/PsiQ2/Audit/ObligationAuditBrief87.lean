import PsiQ2.Audit.ObligationAuditBrief86
import PsiQ2.Analytic.ZeroFreeRegion

/-!
# The obligation audit, extended to Brief 87

`headlineTheoremsBrief86` and `#obligation_audit_through86` are pinned by Brief 86's
fingerprint. Brief 87's headlines (the positivity inequalities on `Re s > 1` and the lift bound,
the zero-free region for `ζ` and for the principal character, Theorem 12.3 (Z1) and its
`Option (ExceptionalData c₁ q)` package, Landau's Theorem 12.5 (Z2) and Page's Corollary 12.7
(Z3)) are listed here, and `#obligation_audit_through87` runs the unchanged audit
(`runObligationAudit`) over the lists of Briefs 68–87. All of them are unconditional, so each
should show no premises; no obligation changes status (`siegelWalfisz_obligation` stays
open).

`scripts/obligation_audit.lean` runs that command, and `check.sh` compares its output
with `PsiQ2/OBLIGATIONS_baseline.txt`. The file contains programs that read the
environment and print; it proves nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- Headline theorems added in Brief 87, all with no premises. -/
def headlineTheoremsBrief87 : List Name :=
  [``PsiQ2.three_four_one, ``PsiQ2.pair_inequality, ``PsiQ2.pair_inequality_lift,
    ``PsiQ2.pair_inequality_one, ``PsiQ2.principal_bound, ``PsiQ2.lift_logDeriv_bound,
    ``PsiQ2.zeta_zeroFreeRegion, ``PsiQ2.principal_zeroFreeRegion, ``PsiQ2.theorem12_3,
    ``PsiQ2.exceptionalZero_option, ``PsiQ2.landau_theorem12_5, ``PsiQ2.page_corollary12_7]

/-- The audit over the headline theorems of Briefs 68–87. -/
elab "#obligation_audit_through87" : command =>
  runObligationAudit (headlineTheorems ++ headlineTheoremsLater ++ headlineTheoremsBrief70 ++
    headlineTheoremsBrief71 ++ headlineTheoremsBrief72 ++ headlineTheoremsBrief73 ++
    headlineTheoremsBrief74 ++ headlineTheoremsBrief75 ++ headlineTheoremsBrief76 ++
    headlineTheoremsBrief77 ++ headlineTheoremsBrief78 ++ headlineTheoremsBrief79 ++
    headlineTheoremsBrief80 ++ headlineTheoremsBrief81 ++ headlineTheoremsBrief82 ++
    headlineTheoremsBrief83 ++ headlineTheoremsBrief84 ++ headlineTheoremsBrief85 ++
    headlineTheoremsBrief86 ++ headlineTheoremsBrief87)

end PsiQ2.ObligationAudit
