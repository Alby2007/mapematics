import PsiQ2.Audit.ObligationAuditBrief89
import PsiQ2.Analytic.SiegelWalfiszPi

/-!
# The obligation audit, extended to Brief 90

`headlineTheoremsBrief89` and `#obligation_audit_through89` are pinned by Brief 89's
fingerprint. Brief 90's headlines (the Siegel–Walfisz theorem for `θ`; the inverted Abel identity
and the bound for `π(N; q, a) − li(N)/φ(q)`; `siegelWalfisz_proved`; and the endpoint for `2p + 1`
with its `Set.Infinite` form) are listed here, and `#obligation_audit_through90` runs the unchanged
audit (`runObligationAudit`) over the lists of Briefs 68–90. All of them are unconditional (the
constants are ineffective, which is not a premise), so each should show no premises. Importing
`SiegelWalfiszPi.lean` puts `siegelWalfisz_proved` into the environment, so the audit now reports
`siegelWalfisz_obligation` as `proved`.

`scripts/obligation_audit.lean` runs that command, and `check.sh` compares its output
with `PsiQ2/OBLIGATIONS_baseline.txt`. The file contains programs that read the
environment and print; it proves nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- Headline theorems added in Brief 90, all with no premises. -/
def headlineTheoremsBrief90 : List Name :=
  [``PsiQ2.siegelWalfisz_theta, ``PsiQ2.primeCountAP_eq_inv_abel,
    ``PsiQ2.primeCountAP_sub_li_le, ``PsiQ2.siegelWalfisz_proved,
    ``PsiQ2.exists_prime_almostPrime_two_mul_add_one,
    ``PsiQ2.infinite_prime_almostPrime_two_mul_add_one]

/-- The audit over the headline theorems of Briefs 68–90. -/
elab "#obligation_audit_through90" : command =>
  runObligationAudit (headlineTheorems ++ headlineTheoremsLater ++ headlineTheoremsBrief70 ++
    headlineTheoremsBrief71 ++ headlineTheoremsBrief72 ++ headlineTheoremsBrief73 ++
    headlineTheoremsBrief74 ++ headlineTheoremsBrief75 ++ headlineTheoremsBrief76 ++
    headlineTheoremsBrief77 ++ headlineTheoremsBrief78 ++ headlineTheoremsBrief79 ++
    headlineTheoremsBrief80 ++ headlineTheoremsBrief81 ++ headlineTheoremsBrief82 ++
    headlineTheoremsBrief83 ++ headlineTheoremsBrief84 ++ headlineTheoremsBrief85 ++
    headlineTheoremsBrief86 ++ headlineTheoremsBrief87 ++ headlineTheoremsBrief88 ++
    headlineTheoremsBrief89 ++ headlineTheoremsBrief90)

end PsiQ2.ObligationAudit
