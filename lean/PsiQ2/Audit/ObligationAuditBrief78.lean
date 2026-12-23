import PsiQ2.Audit.ObligationAuditBrief77
import PsiQ2.SophieGermain.LowerBound.LinearSieveFn

/-!
# The obligation audit, extended to Brief 78

`headlineTheoremsBrief77` and `#obligation_audit_through77` are pinned by Brief 77's
fingerprint. Brief 78's headlines are listed here, and `#obligation_audit_through78`
runs the unchanged audit (`runObligationAudit`) over the lists of Briefs 68–78.

`scripts/obligation_audit.lean` runs that command, and `check.sh` compares its output
with `PsiQ2/OBLIGATIONS_baseline.txt`. The file contains programs that read the
environment and print; it proves nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- Headline theorems added in Brief 78: the bounds B4 and B5 for `h` and `H`, the
support of the functions `f_n`, their recursion, their geometric decay B6 and its
summability corollary. All are unconditional and assume no named hypothesis; they are
the second stage of the proof of `linearSieve_obligation`, which stays open. -/
def headlineTheoremsBrief78 : List Name :=
  [``PsiQ2.LinearSieveFn.hfn_sub_one_le,
   ``PsiQ2.LinearSieveFn.Hfn_le,
   ``PsiQ2.LinearSieveFn.Hfn_three_le,
   ``PsiQ2.LinearSieveFn.fn_eq_zero,
   ``PsiQ2.LinearSieveFn.fn_recursion,
   ``PsiQ2.LinearSieveFn.fn_le_of_odd,
   ``PsiQ2.LinearSieveFn.fn_le_of_even,
   ``PsiQ2.LinearSieveFn.fn_summable_and_tsum_le]

/-- The audit over the headline theorems of Briefs 68–78. -/
elab "#obligation_audit_through78" : command =>
  runObligationAudit (headlineTheorems ++ headlineTheoremsLater ++ headlineTheoremsBrief70 ++
    headlineTheoremsBrief71 ++ headlineTheoremsBrief72 ++ headlineTheoremsBrief73 ++
    headlineTheoremsBrief74 ++ headlineTheoremsBrief75 ++ headlineTheoremsBrief76 ++
    headlineTheoremsBrief77 ++ headlineTheoremsBrief78)

end PsiQ2.ObligationAudit
