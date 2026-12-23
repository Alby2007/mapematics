import PsiQ2.Audit.ObligationAuditBrief81
import PsiQ2.SophieGermain.LowerBound.LinearSieveProof

/-!
# The obligation audit, extended to Brief 82

`headlineTheoremsBrief81` and `#obligation_audit_through81` are pinned by Brief 81's
fingerprint. Brief 82's headlines are listed here, grouped by the steps E1–E5 of the
assembly (§39.1 of `docs/sg_character_large_sieve.md`), then `linearSieve_proved` and
the corollary, and `#obligation_audit_through82` runs the unchanged audit
(`runObligationAudit`) over the lists of Briefs 68–82.

Importing `LinearSieveProof.lean` puts `linearSieve_proved` into the environment, so the
audit's machine-derived status of `linearSieve_obligation` is `proved`.

`scripts/obligation_audit.lean` runs that command, and `check.sh` compares its output
with `PsiQ2/OBLIGATIONS_baseline.txt`. The file contains programs that read the
environment and print; it proves nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- Brief 82, E1: removing the small primes (the sifted-sum identity, monotonicity, the
Axiom 1 identity, the main factor, the remainder comparison). -/
def headlineTheoremsBrief82E1 : List Name :=
  [``PsiQ2.LinearSieveProof.siftedSum_smallSeq,
   ``PsiQ2.LinearSieveProof.siftedSum_anti,
   ``PsiQ2.LinearSieveProof.sieveRemainder_smallSeq,
   ``PsiQ2.LinearSieveProof.sieveV_filter_mul,
   ``PsiQ2.LinearSieveProof.rosserRem_smallSeq_le]

/-- Brief 82, E2: the boundary slack and the dimension condition from Axiom 2. -/
def headlineTheoremsBrief82E2 : List Name :=
  [``PsiQ2.LinearSieveProof.slack_le,
   ``PsiQ2.LinearSieveProof.hdim_of_axiom2]

/-- Brief 82, E3–E4: the level ratio, the lower bound on `V`, the remainder. -/
def headlineTheoremsBrief82E34 : List Name :=
  [``PsiQ2.LinearSieveProof.tendsto_levelRatio,
   ``PsiQ2.LinearSieveProof.sieveV_inv_le,
   ``PsiQ2.LinearSieveProof.rem_le_of_bounds,
   ``PsiQ2.LinearSieveProof.eventually_rem_le]

/-- Brief 82, E3–E5: the three per-`x` cores and the four cases. -/
def headlineTheoremsBrief82Cases : List Name :=
  [``PsiQ2.LinearSieveProof.upper_core,
   ``PsiQ2.LinearSieveProof.lower_core,
   ``PsiQ2.LinearSieveProof.upper_core_one,
   ``PsiQ2.LinearSieveProof.eventually_upper,
   ``PsiQ2.LinearSieveProof.eventually_upper_one,
   ``PsiQ2.LinearSieveProof.eventually_lower,
   ``PsiQ2.LinearSieveProof.eventually_lower_two]

/-- Brief 82: `linearSieve_proved` (no premises) and the corollary for `2p + 1`, whose
only premise is `siegelWalfisz_obligation`. -/
def headlineTheoremsBrief82Final : List Name :=
  [``PsiQ2.linearSieve_proved,
   ``PsiQ2.exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz]

/-- Headline theorems added in Brief 82, the steps in order. -/
def headlineTheoremsBrief82 : List Name :=
  headlineTheoremsBrief82E1 ++ headlineTheoremsBrief82E2 ++ headlineTheoremsBrief82E34 ++
    headlineTheoremsBrief82Cases ++ headlineTheoremsBrief82Final

/-- The audit over the headline theorems of Briefs 68–82. -/
elab "#obligation_audit_through82" : command =>
  runObligationAudit (headlineTheorems ++ headlineTheoremsLater ++ headlineTheoremsBrief70 ++
    headlineTheoremsBrief71 ++ headlineTheoremsBrief72 ++ headlineTheoremsBrief73 ++
    headlineTheoremsBrief74 ++ headlineTheoremsBrief75 ++ headlineTheoremsBrief76 ++
    headlineTheoremsBrief77 ++ headlineTheoremsBrief78 ++ headlineTheoremsBrief79 ++
    headlineTheoremsBrief80 ++ headlineTheoremsBrief81 ++ headlineTheoremsBrief82)

end PsiQ2.ObligationAudit
