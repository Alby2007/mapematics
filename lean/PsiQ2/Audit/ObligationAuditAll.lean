import PsiQ2.Audit.ObligationAuditBrief116
import PsiQ2.Audit.ObligationAuditGt21
import PsiQ2.SophieGermain.LowerBound.WellFactorableHyp

/-!
# The obligation audit over both tracks

The sieve briefs (68-116) and the group-theory briefs (gt-brief-02 to gt-brief-21) were developed
on separate branches of one history, each with its own chain of audit modules. This module audits
the headline theorems of both, with the gt-brief-12 runner, which adds the parameterised
hypothesis `SecondFamilyWitnessesFrom` to the named hypotheses.

`scripts/obligation_audit.lean` runs `#obligation_audit_combined`, and `check.sh` compares its
output with `PsiQ2/OBLIGATIONS_baseline.txt`. The file contains programs that read the environment
and print; it proves nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- The audit over the headline theorems of both tracks. -/
elab "#obligation_audit_combined" : command =>
  runObligationAuditGt12 ((headlineTheorems ++
    headlineTheoremsLater ++
    headlineTheoremsBrief70 ++
    headlineTheoremsBrief71 ++
    headlineTheoremsBrief72 ++
    headlineTheoremsBrief73 ++
    headlineTheoremsBrief74 ++
    headlineTheoremsBrief75 ++
    headlineTheoremsBrief76 ++
    headlineTheoremsBrief77 ++
    headlineTheoremsBrief78 ++
    headlineTheoremsBrief79 ++
    headlineTheoremsBrief80 ++
    headlineTheoremsBrief81 ++
    headlineTheoremsBrief82 ++
    headlineTheoremsBrief83 ++
    headlineTheoremsBrief84 ++
    headlineTheoremsBrief85 ++
    headlineTheoremsBrief86 ++
    headlineTheoremsBrief87 ++
    headlineTheoremsBrief88 ++
    headlineTheoremsBrief89 ++
    headlineTheoremsBrief90 ++
    headlineTheoremsBrief91 ++
    headlineTheoremsBrief93 ++
    headlineTheoremsBrief94 ++
    headlineTheoremsBrief95 ++
    headlineTheoremsBrief97 ++
    headlineTheoremsBrief98 ++
    headlineTheoremsBrief99 ++
    headlineTheoremsBrief100 ++
    headlineTheoremsBrief102 ++
    headlineTheoremsBrief105 ++
    headlineTheoremsBrief107 ++
    headlineTheoremsBrief108 ++
    headlineTheoremsBrief109 ++
    headlineTheoremsBrief110 ++
    headlineTheoremsBrief112 ++
    headlineTheoremsBrief113 ++
    headlineTheoremsBrief116 ++
    headlineTheoremsGt02 ++
    headlineTheoremsGt03 ++
    headlineTheoremsGt04 ++
    headlineTheoremsGt05 ++
    headlineTheoremsGt07 ++
    headlineTheoremsGt12 ++
    headlineTheoremsGt14 ++
    headlineTheoremsGt15 ++
    headlineTheoremsGt16 ++
    headlineTheoremsGt17 ++
    headlineTheoremsGt18 ++
    headlineTheoremsGt19 ++
    headlineTheoremsGt20 ++
    headlineTheoremsGt21).eraseDups)

end PsiQ2.ObligationAudit
