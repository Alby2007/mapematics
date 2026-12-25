import PsiQ2.Audit.ObligationAuditBrief98
import PsiQ2.SophieGermain.LowerBound.SwitchedSieveGen

/-!
# The obligation audit, extended to Brief 99

Brief 99 adds the switched side of Chen's chain for general exponents
(`SophieGermain/LowerBound/SwitchedDistributionGen.lean`, `SwitchedMassGen.lean`,
`SwitchedGrid8.lean`, `SwitchedBVGen.lean`, `SwitchedSieveGen.lean`). The conditional
headlines list `siegelWalfisz_obligation` (and `linearSieve_obligation` for the switched
sums) as premises; their `_proved` forms, the grid sums and `chenMarginD8_ge` have none.
`#obligation_audit_through99` runs the unchanged audit (`runObligationAudit`) over the lists
of Briefs 68–99.

`scripts/obligation_audit.lean` runs that command, and `check.sh` compares its output
with `PsiQ2/OBLIGATIONS_baseline.txt`. The file contains programs that read the
environment and print; it proves nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- Headline theorems added in Brief 99. -/
def headlineTheoremsBrief99 : List Name :=
  [``PsiQ2.SwitchedMassGen.switchedWGen_le_gridCol,
    ``PsiQ2.SwitchedMassGen.switchedW_le_grid_of_gridCol,
    ``PsiQ2.SwitchedGrid8.gridSum8_zero_le,
    ``PsiQ2.SwitchedGrid8.gridSum8_one_le,
    ``PsiQ2.SwitchedGrid8.switchedMass8_le,
    ``PsiQ2.SwitchedGrid8.switchedMass8_le_proved,
    ``PsiQ2.SwitchedGrid8.chenMarginD8_ge,
    ``PsiQ2.SwitchedBVGen.switchedDistributionGen_of_siegelWalfisz,
    ``PsiQ2.SwitchedBVGen.switchedDistributionGen_proved,
    ``PsiQ2.SwitchedBVGen.switchedDistribution8_of_siegelWalfisz,
    ``PsiQ2.SwitchedBVGen.switchedDistribution8_proved,
    ``PsiQ2.SwitchedBVGen.switchedDistribution_of_siegelWalfisz_viaGen,
    ``PsiQ2.SwitchedSieveGen.V1_ratio_tendsto_gen,
    ``PsiQ2.SwitchedSieveGen.V1_ratio_tendsto_eight,
    ``PsiQ2.SwitchedSieveGen.switched_upper_normalisedGen,
    ``PsiQ2.SwitchedSieveGen.switchedW8_ge,
    ``PsiQ2.SwitchedSieveGen.switched_upper8,
    ``PsiQ2.SwitchedSieveGen.switched_upper8_proved,
    ``PsiQ2.SwitchedSieveGen.switchedSum8_upper,
    ``PsiQ2.SwitchedSieveGen.switchedSum8_upper_proved]

/-- The audit over the headline theorems of Briefs 68–99. -/
elab "#obligation_audit_through99" : command =>
  runObligationAudit (headlineTheorems ++ headlineTheoremsLater ++ headlineTheoremsBrief70 ++
    headlineTheoremsBrief71 ++ headlineTheoremsBrief72 ++ headlineTheoremsBrief73 ++
    headlineTheoremsBrief74 ++ headlineTheoremsBrief75 ++ headlineTheoremsBrief76 ++
    headlineTheoremsBrief77 ++ headlineTheoremsBrief78 ++ headlineTheoremsBrief79 ++
    headlineTheoremsBrief80 ++ headlineTheoremsBrief81 ++ headlineTheoremsBrief82 ++
    headlineTheoremsBrief83 ++ headlineTheoremsBrief84 ++ headlineTheoremsBrief85 ++
    headlineTheoremsBrief86 ++ headlineTheoremsBrief87 ++ headlineTheoremsBrief88 ++
    headlineTheoremsBrief89 ++ headlineTheoremsBrief90 ++ headlineTheoremsBrief91 ++
    headlineTheoremsBrief93 ++ headlineTheoremsBrief94 ++ headlineTheoremsBrief95 ++
    headlineTheoremsBrief97 ++ headlineTheoremsBrief98 ++ headlineTheoremsBrief99)

end PsiQ2.ObligationAudit
