import PsiQ2.Audit.ObligationAuditBrief80
import PsiQ2.SophieGermain.LowerBound.LinearSieveMain

/-!
# The obligation audit, extended to Brief 81

`headlineTheoremsBrief80` and `#obligation_audit_through80` are pinned by Brief 80's
fingerprint. Brief 81's headlines are listed here, grouped by the brief's deliverables
(D1–D5, with the bound on `Σ τ_n` on its own) so that each can be checked separately, and
`#obligation_audit_through81` runs the unchanged audit (`runObligationAudit`) over the
lists of Briefs 68–81.

`scripts/obligation_audit.lean` runs that command, and `check.sh` compares its output
with `PsiQ2/OBLIGATIONS_baseline.txt`. The file contains programs that read the
environment and print; it proves nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- Brief 81, D1: the insertion lemmas, the telescoping, the main-term identity and
`G⁺ = V + Σ_{odd} T_n`, `G⁻ = V − Σ_{even} T_n`. -/
def headlineTheoremsBrief81D1 : List Name :=
  [``PsiQ2.LinearSieveMain.rosserG_insert,
   ``PsiQ2.LinearSieveMain.Psi_insert,
   ``PsiQ2.LinearSieveMain.sum_delta_Vb,
   ``PsiQ2.LinearSieveMain.rosserG_eq_sub_Psi,
   ``PsiQ2.LinearSieveMain.rosserG_upper_eq,
   ``PsiQ2.LinearSieveMain.rosserG_lower_eq]

/-- Brief 81, D2: the recursion and `T₁`. -/
def headlineTheoremsBrief81D2 : List Name :=
  [``PsiQ2.LinearSieveMain.Tn_succ,
   ``PsiQ2.LinearSieveMain.Tn_one,
   ``PsiQ2.LinearSieveMain.Tn_one_eq,
   ``PsiQ2.LinearSieveMain.Tn_one_eq_zero]

/-- Brief 81, D3: partial summation, the core for any `J` and the integral form. -/
def headlineTheoremsBrief81D3 : List Name :=
  [``PsiQ2.LinearSieveMain.partial_summation_core,
   ``PsiQ2.LinearSieveMain.partial_summation]

/-- Brief 81: the bound `Σ τ_n ⩽ 29600`. -/
def headlineTheoremsBrief81Tau : List Name :=
  [``PsiQ2.LinearSieveMain.sum_tauSeq_le]

/-- Brief 81, D4: the case `n = 1`, the recursion bound, (★), the two closing
inequalities and the induction for both parities. -/
def headlineTheoremsBrief81D4 : List Name :=
  [``PsiQ2.LinearSieveMain.Tn_one_le,
   ``PsiQ2.LinearSieveMain.Tn_succ_le,
   ``PsiQ2.LinearSieveMain.star_bound,
   ``PsiQ2.LinearSieveMain.caseA_alg,
   ``PsiQ2.LinearSieveMain.caseB_alg,
   ``PsiQ2.LinearSieveMain.Tn_le]

/-- Brief 81, D5: `G⁺ ⩽ V(z)(𝔽(s) + 29600ε)` and `G⁻ ⩾ V(z)(𝕗(s) − 29600ε)`. -/
def headlineTheoremsBrief81D5 : List Name :=
  [``PsiQ2.LinearSieveMain.rosserG_upper_le,
   ``PsiQ2.LinearSieveMain.rosserG_lower_ge]

/-- Headline theorems added in Brief 81, the deliverables in order. All are unconditional
and assume no named hypothesis; they are the fifth stage of the proof of
`linearSieve_obligation`, which stays open. -/
def headlineTheoremsBrief81 : List Name :=
  headlineTheoremsBrief81D1 ++ headlineTheoremsBrief81D2 ++ headlineTheoremsBrief81D3 ++
    headlineTheoremsBrief81Tau ++ headlineTheoremsBrief81D4 ++ headlineTheoremsBrief81D5

/-- The audit over the headline theorems of Briefs 68–81. -/
elab "#obligation_audit_through81" : command =>
  runObligationAudit (headlineTheorems ++ headlineTheoremsLater ++ headlineTheoremsBrief70 ++
    headlineTheoremsBrief71 ++ headlineTheoremsBrief72 ++ headlineTheoremsBrief73 ++
    headlineTheoremsBrief74 ++ headlineTheoremsBrief75 ++ headlineTheoremsBrief76 ++
    headlineTheoremsBrief77 ++ headlineTheoremsBrief78 ++ headlineTheoremsBrief79 ++
    headlineTheoremsBrief80 ++ headlineTheoremsBrief81)

end PsiQ2.ObligationAudit
