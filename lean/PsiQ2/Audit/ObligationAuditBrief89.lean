import PsiQ2.Audit.ObligationAuditBrief88
import PsiQ2.Analytic.Siegel

/-!
# The obligation audit, extended to Brief 89

`headlineTheoremsBrief88` and `#obligation_audit_through88` are pinned by Brief 88's
fingerprint. Brief 89's headlines (the non-negativity of Goldfeld's coefficients and their
Dirichlet series; the bounds for `L(1, ψ)`, `L′`, `L(1, χ)` at a zero, the growth of Goldfeld's
`F`, and realness; the Riesz–Mellin identity and Goldfeld's inequality; Siegel's theorem in the
forms of Theorems 12.9 and 12.10 and for the exceptional data; and the Siegel–Walfisz theorem for
`ψ`) are listed here, and `#obligation_audit_through89` runs the unchanged audit
(`runObligationAudit`) over the lists of Briefs 68–89. All of them are unconditional (the constant
of Siegel's theorem is ineffective, which is not a premise), so each should show no premises; no
obligation changes status (`siegelWalfisz_obligation` stays open).

`scripts/obligation_audit.lean` runs that command, and `check.sh` compares its output
with `PsiQ2/OBLIGATIONS_baseline.txt`. The file contains programs that read the
environment and print; it proves nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- Headline theorems added in Brief 89, all with no premises. -/
def headlineTheoremsBrief89 : List Name :=
  [``PsiQ2.goldF_nonneg, ``PsiQ2.LSeries_goldF, ``PsiQ2.LFunction_one_norm_le_log,
    ``PsiQ2.deriv_LFunction_norm_le_log, ``PsiQ2.LFunction_one_norm_le_of_zero,
    ``PsiQ2.LFunction_one_norm_le_of_zero_crude, ``PsiQ2.goldFL_norm_le,
    ``PsiQ2.LFunction_real_im_eq_zero, ``PsiQ2.rieszMellin, ``PsiQ2.goldfeld_inequality,
    ``PsiQ2.siegel_theorem12_9, ``PsiQ2.siegel_theorem12_10, ``PsiQ2.siegel_exData,
    ``PsiQ2.siegelWalfisz_psi]

/-- The audit over the headline theorems of Briefs 68–89. -/
elab "#obligation_audit_through89" : command =>
  runObligationAudit (headlineTheorems ++ headlineTheoremsLater ++ headlineTheoremsBrief70 ++
    headlineTheoremsBrief71 ++ headlineTheoremsBrief72 ++ headlineTheoremsBrief73 ++
    headlineTheoremsBrief74 ++ headlineTheoremsBrief75 ++ headlineTheoremsBrief76 ++
    headlineTheoremsBrief77 ++ headlineTheoremsBrief78 ++ headlineTheoremsBrief79 ++
    headlineTheoremsBrief80 ++ headlineTheoremsBrief81 ++ headlineTheoremsBrief82 ++
    headlineTheoremsBrief83 ++ headlineTheoremsBrief84 ++ headlineTheoremsBrief85 ++
    headlineTheoremsBrief86 ++ headlineTheoremsBrief87 ++ headlineTheoremsBrief88 ++
    headlineTheoremsBrief89)

end PsiQ2.ObligationAudit
