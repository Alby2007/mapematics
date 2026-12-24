import PsiQ2.Audit.ObligationAuditBrief90
import PsiQ2.Sanity

/-!
# The obligation audit, extended to Brief 91

Brief 91 is a statement-fidelity audit and adds no mathematics. Its only new
declarations are the sanity checks of `PsiQ2/Sanity.lean`: small closed instances
that pin what the definitions mean (`IsAlmostPrime` counts with multiplicity,
excludes `0` and admits `1`; `primeCountAP`, `piSG` and `logIntegral` at small
arguments; the endpoint predicate at small primes; `exData` below modulus `3`).
They are listed here as headlines, each with no premises, and
`#obligation_audit_through91` runs the unchanged audit (`runObligationAudit`) over
the lists of Briefs 68–91.

`scripts/obligation_audit.lean` runs that command, and `check.sh` compares its output
with `PsiQ2/OBLIGATIONS_baseline.txt`. The file contains programs that read the
environment and print; it proves nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- Headline theorems added in Brief 91: the sanity checks, all with no premises. -/
def headlineTheoremsBrief91 : List Name :=
  [``PsiQ2.sanity_isAlmostPrime_15, ``PsiQ2.sanity_isAlmostPrime_25, ``PsiQ2.sanity_not_isAlmostPrime_30, ``PsiQ2.sanity_not_isAlmostPrime_27, ``PsiQ2.sanity_not_isAlmostPrime_0, ``PsiQ2.sanity_isAlmostPrime_1, ``PsiQ2.sanity_primeCountAP_100_4_1, ``PsiQ2.sanity_primeCountAP_100_4_3, ``PsiQ2.sanity_endpoint_2, ``PsiQ2.sanity_endpoint_3, ``PsiQ2.sanity_endpoint_5, ``PsiQ2.sanity_endpoint_7, ``PsiQ2.sanity_endpoint_11, ``PsiQ2.sanity_not_endpoint_13, ``PsiQ2.sanity_isSophieGermain_11, ``PsiQ2.sanity_not_isSophieGermain_7, ``PsiQ2.sanity_piSG_30, ``PsiQ2.sanity_logIntegral_two, ``PsiQ2.sanity_exData_two]

/-- The audit over the headline theorems of Briefs 68–91. -/
elab "#obligation_audit_through91" : command =>
  runObligationAudit (headlineTheorems ++ headlineTheoremsLater ++ headlineTheoremsBrief70 ++
    headlineTheoremsBrief71 ++ headlineTheoremsBrief72 ++ headlineTheoremsBrief73 ++
    headlineTheoremsBrief74 ++ headlineTheoremsBrief75 ++ headlineTheoremsBrief76 ++
    headlineTheoremsBrief77 ++ headlineTheoremsBrief78 ++ headlineTheoremsBrief79 ++
    headlineTheoremsBrief80 ++ headlineTheoremsBrief81 ++ headlineTheoremsBrief82 ++
    headlineTheoremsBrief83 ++ headlineTheoremsBrief84 ++ headlineTheoremsBrief85 ++
    headlineTheoremsBrief86 ++ headlineTheoremsBrief87 ++ headlineTheoremsBrief88 ++
    headlineTheoremsBrief89 ++ headlineTheoremsBrief90 ++ headlineTheoremsBrief91)

end PsiQ2.ObligationAudit
