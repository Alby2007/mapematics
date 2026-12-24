import PsiQ2.Audit.ObligationAuditBrief87
import PsiQ2.Analytic.PerronShift

/-!
# The obligation audit, extended to Brief 88

`headlineTheoremsBrief87` and `#obligation_audit_through87` are pinned by Brief 87's
fingerprint. Brief 88's headlines (the Perron formula for `ψ(x, χ)` with `LFunction`, the
exceptional data for every `q` and its zero property, the orthogonality for `ψ(x; q, a)`, the
bound (B4′) for `L′/L` on the rectangle, E3 in general form and at `T = exp(√log x)`, Theorem 12.4
(E4) with the exceptional term `ε(a) x^{β₁}/(β₁ φ(q))`, `χ₁(a)⁻¹ = χ₁(a)`, and the inclusion lemma
`(log x)^A ⩽ exp(√log x)` with its composition) are listed here, and
`#obligation_audit_through88` runs the unchanged audit (`runObligationAudit`) over the lists of
Briefs 68–88. All of them are unconditional, so each should show no premises; no obligation
changes status (`siegelWalfisz_obligation` stays open).

`scripts/obligation_audit.lean` runs that command, and `check.sh` compares its output
with `PsiQ2/OBLIGATIONS_baseline.txt`. The file contains programs that read the
environment and print; it proves nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- Headline theorems added in Brief 88, all with no premises. -/
def headlineTheoremsBrief88 : List Name :=
  [``PsiQ2.perronPsiChi_LFunction, ``PsiQ2.exData_spec, ``PsiQ2.psiAP_orthogonality,
    ``PsiQ2.logDeriv_rect_bound, ``PsiQ2.shift_rectBoundary, ``PsiQ2.psiChi_estimate,
    ``PsiQ2.psiChi_estimate_sqrt, ``PsiQ2.exChar_inv, ``PsiQ2.theorem12_4,
    ``PsiQ2.log_pow_le_exp_sqrt_log, ``PsiQ2.theorem12_4_logPower]

/-- The audit over the headline theorems of Briefs 68–88. -/
elab "#obligation_audit_through88" : command =>
  runObligationAudit (headlineTheorems ++ headlineTheoremsLater ++ headlineTheoremsBrief70 ++
    headlineTheoremsBrief71 ++ headlineTheoremsBrief72 ++ headlineTheoremsBrief73 ++
    headlineTheoremsBrief74 ++ headlineTheoremsBrief75 ++ headlineTheoremsBrief76 ++
    headlineTheoremsBrief77 ++ headlineTheoremsBrief78 ++ headlineTheoremsBrief79 ++
    headlineTheoremsBrief80 ++ headlineTheoremsBrief81 ++ headlineTheoremsBrief82 ++
    headlineTheoremsBrief83 ++ headlineTheoremsBrief84 ++ headlineTheoremsBrief85 ++
    headlineTheoremsBrief86 ++ headlineTheoremsBrief87 ++ headlineTheoremsBrief88)

end PsiQ2.ObligationAudit
