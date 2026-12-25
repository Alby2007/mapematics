import PsiQ2.Audit.ObligationAuditBrief99
import PsiQ2.SanityChen8

/-!
# The obligation audit, extended to Brief 100

Brief 100 assembles Chen's chain at `(1/8, 3/10)` (`SophieGermain/LowerBound/ChenDyadic8.lean`,
`ChenException8.lean`, `ChenCount8.lean`) and pins the count at `X = 10`
(`PsiQ2/SanityChen8.lean`). The conditional headlines `dyadicWeighted8_ge_quant` and
`chenCount8_lower_of` list `linearSieve_obligation` and `siegelWalfisz_obligation` as
premises; the headline `chenCount8_lower`, the `_proved` forms, the exceptional-set
theorems, the chain and the sanity anchors have none. `#obligation_audit_through100` runs
the unchanged audit (`runObligationAudit`) over the lists of Briefs 68–100.

`scripts/obligation_audit.lean` runs that command, and `check.sh` compares its output
with `PsiQ2/OBLIGATIONS_baseline.txt`. The file contains programs that read the
environment and print; it proves nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- Headline theorems added in Brief 100. -/
def headlineTheoremsBrief100 : List Name :=
  [``PsiQ2.ChenDyadic8.dyadicWeighted8_ge,
    ``PsiQ2.ChenDyadic8.NS_lt_zGen_mul_yGen_cube8,
    ``PsiQ2.ChenDyadic8.V1_zChenGen_ge,
    ``PsiQ2.ChenDyadic8.V1_zChen_ge_viaGen,
    ``PsiQ2.ChenDyadic8.dyadicWeighted8_ge_quant,
    ``PsiQ2.ChenDyadic8.dyadicWeighted8_ge_quant_proved,
    ``PsiQ2.ChenException8.card_dyadicExc8_le,
    ``PsiQ2.ChenException8.exc8_small,
    ``PsiQ2.ChenCount8.dyadicWeighted8_sub_exc_le,
    ``PsiQ2.ChenCount8.chenCount8_lower_of,
    ``PsiQ2.ChenCount8.chenCount8_lower,
    ``PsiQ2.ChenCount8.chenCount8_lower_omega,
    ``PsiQ2.ChenCount8.chenCount8_eq,
    ``PsiQ2.ChenCount8.chenCount8_lower_named,
    ``PsiQ2.ChenCount8.chenCount8_chain,
    ``PsiQ2.ChenCount8.chenCountExp2_lower_of_8,
    ``PsiQ2.ChenCount8.chenCountExp_lower_of_8,
    ``PsiQ2.ChenCount8.chenCount_lower_of_8,
    ``PsiQ2.ChenCount8.chenCount_plain_lower_of_8,
    ``PsiQ2.ChenCount8.exists_prime_almostPrime_two_mul_add_one_of_chenCount8,
    ``PsiQ2.ChenCount8.sanity_chenCount8_10,
    ``PsiQ2.ChenCount8.sanity_chenCount8_explicit_10]

/-- The audit over the headline theorems of Briefs 68–100. -/
elab "#obligation_audit_through100" : command =>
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
    headlineTheoremsBrief100)

end PsiQ2.ObligationAudit
