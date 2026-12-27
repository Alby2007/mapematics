import PsiQ2.Audit.ObligationAuditBrief113
import PsiQ2.SophieGermain.LowerBound.ChenChain1394
import PsiQ2.SophieGermain.LowerBound.ChenChain748
import PsiQ2.SanityChen116

/-!
# The obligation audit, extended to Brief 116

Brief 116 adds two unconditional counts by new files only, at finer grids and the cover threshold
`1 + 10⁻⁵`: `chenCount1394_lower` (factor size `X^{13/94}`, Theorem 41's constant `K`) in
`ChenMargin1394.lean`, `SwitchedGrid1394.lean`, `ChenCount1394.lean`, `ChenChain1394.lean`, and
`chenCount748_lower` (factor size `X^{7/48}`, the smaller constant `(21/100)·K`) in the
corresponding `748` files; the cover lemma at `1 + 10⁻⁵` is in `ChenCover5.lean`. Every headline
here is unconditional except the two `_lower_of` counts, which take the proved
`linearSieve_obligation` and `siegelWalfisz_obligation` (`premises = []` for the `_lower` forms).
Nothing here discharges `wellFactorableWeights_obligation`; the `3/11` count is unchanged and
conditional. `#obligation_audit_through116` runs the unchanged audit (`runObligationAudit`) over
the lists of Briefs 68-116.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- Headline theorems added in Brief 116. -/
def headlineTheoremsBrief116 : List Name :=
  [``PsiQ2.ChenCount1394.chenCount1394_lower,
    ``PsiQ2.ChenCount1394.chenCount1394_lower_omega,
    ``PsiQ2.ChenCount1394.chenCount1394_lower_named,
    ``PsiQ2.ChenCount1394.chenCount1394_lower_of,
    ``PsiQ2.ChenChain1394.chenCount1394_le_chenCount1396,
    ``PsiQ2.ChenChain1394.chenCount1394_chain,
    ``PsiQ2.ChenChain1394.chenCount1396_lower_of_1394,
    ``PsiQ2.ChenChain1394.exists_prime_almostPrime_two_mul_add_one_of_chenCount1394,
    ``PsiQ2.ChenCount748.chenCount748_lower,
    ``PsiQ2.ChenCount748.chenCount748_lower_omega,
    ``PsiQ2.ChenCount748.chenCount748_lower_named,
    ``PsiQ2.ChenCount748.chenCount748_lower_of,
    ``PsiQ2.ChenChain748.chenCount748_le_chenCount1394,
    ``PsiQ2.ChenChain748.chenCount748_chain,
    ``PsiQ2.ChenChain748.chenCount1394_lower_of_748,
    ``PsiQ2.ChenChain748.exists_prime_almostPrime_two_mul_add_one_of_chenCount748,
    ``PsiQ2.ChenMargin1394.chenMargin1394_ge,
    ``PsiQ2.ChenMargin748.chenMargin748_ge,
    ``PsiQ2.SwitchedGrid1394.chenMarginD1394_ge,
    ``PsiQ2.SwitchedGrid748.chenMarginD748_ge,
    ``PsiQ2.SwitchedGrid1394.switchedMass1394_le_proved,
    ``PsiQ2.SwitchedGrid748.switchedMass748_le_proved,
    ``PsiQ2.ChenCover5.four_mul_add_three_lt_of_tc5,
    ``PsiQ2.ChenCover5.eventually_four_mul_add_three_lt_tc5,
    ``PsiQ2.SanityChen116.sanity_chenCount1394_10,
    ``PsiQ2.SanityChen116.sanity_chenCount748_10  ]

elab "#obligation_audit_through116" : command =>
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
    headlineTheoremsBrief100 ++ headlineTheoremsBrief102 ++ headlineTheoremsBrief105 ++
    headlineTheoremsBrief107 ++
    headlineTheoremsBrief108 ++
    headlineTheoremsBrief109 ++
    headlineTheoremsBrief110 ++
    headlineTheoremsBrief112 ++
    headlineTheoremsBrief113 ++
    headlineTheoremsBrief116)

end PsiQ2.ObligationAudit
