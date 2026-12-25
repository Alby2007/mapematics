import PsiQ2.Audit.ObligationAuditBrief100
import PsiQ2.SanityChen1396
import PsiQ2.SophieGermain.LowerBound.ChenCount8b

/-!
# The obligation audit, extended to Brief 102

Brief 102 proves Chen's assembly for general `(α, β)` with the margin budget as a parameter
(`SophieGermain/LowerBound/ChenAssemblyGen.lean`), and instantiates it at `(13/96, 29/100)`
(`ChenMargin1396.lean`, `SwitchedGrid1396.lean`, `ChenCount1396.lean`) and at
`(1/8, 147/500)` (`ChenMargin8b.lean`, `SwitchedGrid8b.lean`, `ChenCount8b.lean`), with the
chain in `ChenChain1396.lean` and the count at `X = 10` pinned in `PsiQ2/SanityChen1396.lean`.
The conditional headlines (`chenCountGen_lower_of`, `chenCount8_lower_of_gen`,
`chenCount1396_lower_of`, `chenCount8b_lower_of`, the conditional masses) list their
obligations as premises; the counts `chenCount1396_lower` and `chenCount8b_lower`, the
margins, the `_proved` masses, the corollaries and the sanity anchors have none. Brief 101
added no headline. `#obligation_audit_through102` runs the unchanged audit
(`runObligationAudit`) over the lists of Briefs 68–102.

`scripts/obligation_audit.lean` runs that command, and `check.sh` compares its output
with `PsiQ2/OBLIGATIONS_baseline.txt`. The file contains programs that read the
environment and print; it proves nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- Headline theorems added in Brief 102. -/
def headlineTheoremsBrief102 : List Name :=
  [``PsiQ2.ChenAssemblyGen.chenCountGen_lower_of,
    ``PsiQ2.ChenAssemblyGen.chenCount8_lower_of_gen,
    ``PsiQ2.ChenAssemblyGen.dyadicWeightedGen_ge_quant,
    ``PsiQ2.ChenAssemblyGen.card_dyadicExcGen_le,
    ``PsiQ2.ChenMargin1396.chenMargin1396_ge,
    ``PsiQ2.SwitchedGrid1396.switchedMass1396_le,
    ``PsiQ2.SwitchedGrid1396.switchedMass1396_le_proved,
    ``PsiQ2.SwitchedGrid1396.chenMarginD1396_ge,
    ``PsiQ2.ChenCount1396.chenCount1396_lower_of,
    ``PsiQ2.ChenCount1396.chenCount1396_lower,
    ``PsiQ2.ChenCount1396.chenCount1396_lower_omega,
    ``PsiQ2.ChenCount1396.chenCount1396_eq,
    ``PsiQ2.ChenCount1396.chenCount1396_lower_named,
    ``PsiQ2.ChenMargin8b.chenMargin8b_ge,
    ``PsiQ2.SwitchedGrid8b.switchedMass8b_le,
    ``PsiQ2.SwitchedGrid8b.switchedMass8b_le_proved,
    ``PsiQ2.SwitchedGrid8b.chenMarginD8b_ge,
    ``PsiQ2.ChenCount8b.chenCount8b_lower_of,
    ``PsiQ2.ChenCount8b.chenCount8b_lower,
    ``PsiQ2.ChenCount8b.chenCount8b_lower_omega,
    ``PsiQ2.ChenCount8b.chenCount8b_lower_named,
    ``PsiQ2.ChenCount8b.chenCount8b_const_ratio,
    ``PsiQ2.ChenCount8b.chenCount8_lower_of_8b,
    ``PsiQ2.ChenChain1396.chenCount1396_le_chenCount8,
    ``PsiQ2.ChenChain1396.chenCount1396_chain,
    ``PsiQ2.ChenChain1396.chenCount8_lower_of_1396,
    ``PsiQ2.ChenChain1396.chenCount_plain_lower_of_1396,
    ``PsiQ2.ChenChain1396.exists_prime_almostPrime_two_mul_add_one_of_chenCount1396,
    ``PsiQ2.ChenCount1396.sanity_chenCount1396_10,
    ``PsiQ2.ChenCount1396.sanity_chenCount1396_explicit_10]

/-- The audit over the headline theorems of Briefs 68–102. -/
elab "#obligation_audit_through102" : command =>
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
    headlineTheoremsBrief100 ++ headlineTheoremsBrief102)

end PsiQ2.ObligationAudit
