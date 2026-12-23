import PsiQ2.Audit.ObligationAuditBrief79
import PsiQ2.SophieGermain.LowerBound.LinearSieveConst

/-!
# The obligation audit, extended to Brief 80

`headlineTheoremsBrief79` and `#obligation_audit_through79` are pinned by Brief 79's
fingerprint. Brief 80's headlines are listed here, grouped by the brief's five
deliverables so that each can be checked separately, and `#obligation_audit_through80`
runs the unchanged audit (`runObligationAudit`) over the lists of Briefs 68–80.

`scripts/obligation_audit.lean` runs that command, and `check.sh` compares its output
with `PsiQ2/OBLIGATIONS_baseline.txt`. The file contains programs that read the
environment and print; it proves nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- Brief 80, deliverable 1 (J1–J4, J6): `Ein`, `φ`, the convergence of the improper
integrals, the derivative of `q` and its bounds. -/
def headlineTheoremsBrief80D1 : List Name :=
  [``PsiQ2.LinearSieveConst.Ein_hasDerivAt,
   ``PsiQ2.LinearSieveConst.Ein_continuous,
   ``PsiQ2.LinearSieveConst.Ein_nonneg,
   ``PsiQ2.LinearSieveConst.Ein_le,
   ``PsiQ2.LinearSieveConst.phiE_le_one,
   ``PsiQ2.LinearSieveConst.exp_neg_le_phiE,
   ``PsiQ2.LinearSieveConst.phiE_zero,
   ``PsiQ2.LinearSieveConst.phiE_continuous,
   ``PsiQ2.LinearSieveConst.integrableOn_qInt,
   ``PsiQ2.LinearSieveConst.integrableOn_qDerivInt,
   ``PsiQ2.LinearSieveConst.qfun_hasDerivAt,
   ``PsiQ2.LinearSieveConst.qfun_le,
   ``PsiQ2.LinearSieveConst.le_qfun,
   ``PsiQ2.LinearSieveConst.qfun_pos,
   ``PsiQ2.LinearSieveConst.qfun_continuousOn]

/-- Brief 80, deliverable 2 (J5, J12, J13): the boundary terms, each limit its own lemma. -/
def headlineTheoremsBrief80D2 : List Name :=
  [``PsiQ2.LinearSieveConst.boundary_zero,
   ``PsiQ2.LinearSieveConst.boundary_atTop,
   ``PsiQ2.LinearSieveConst.qfun_succ_eq,
   ``PsiQ2.LinearSieveConst.mul_deriv_qfun,
   ``PsiQ2.LinearSieveConst.integral_exp_neg_mul_phiE,
   ``PsiQ2.LinearSieveConst.tendsto_mul_phiE_qfun_one,
   ``PsiQ2.LinearSieveConst.integral_einInt_by_parts,
   ``PsiQ2.LinearSieveConst.boundary_log_zero,
   ``PsiQ2.LinearSieveConst.Ein_sub_log_eq]

/-- Brief 80, deliverable 3 (J14, J15): the link to Euler's constant. -/
def headlineTheoremsBrief80D3 : List Name :=
  [``PsiQ2.LinearSieveConst.integrableOn_log_mul_exp_neg,
   ``PsiQ2.LinearSieveConst.tendsto_Ein_sub_log,
   ``PsiQ2.LinearSieveConst.tendsto_mul_phiE_exp,
   ``PsiQ2.LinearSieveConst.qfun_one_eq]

/-- Brief 80, deliverable 4 (the system for `P`, J7–J11): `A = 2e^γ`. -/
def headlineTheoremsBrief80D4 : List Name :=
  [``PsiQ2.LinearSieveConst.Pfn_eq_div,
   ``PsiQ2.LinearSieveConst.mul_Pfn_eq_integral,
   ``PsiQ2.LinearSieveConst.Adj_eq,
   ``PsiQ2.LinearSieveConst.Adj_const,
   ``PsiQ2.LinearSieveConst.tendsto_mul_qfun,
   ``PsiQ2.LinearSieveConst.tendsto_Pfn,
   ``PsiQ2.LinearSieveConst.tendsto_adj_integral,
   ``PsiQ2.LinearSieveConst.tendsto_Adj,
   ``PsiQ2.LinearSieveConst.Adj_two_eq,
   ``PsiQ2.LinearSieveConst.Aconst_eq_two_exp_eulerMascheroni]

/-- Brief 80, deliverable 5: the match with the registered closed forms on `[1, 5]` and
`[2, 6]`, step by step. -/
def headlineTheoremsBrief80D5 : List Name :=
  [``PsiQ2.LinearSieveConst.FF_eq_on_one_three,
   ``PsiQ2.LinearSieveConst.ff_eq_on_two_four,
   ``PsiQ2.LinearSieveConst.FF_eq_on_three_five,
   ``PsiQ2.LinearSieveConst.ff_eq_on_four_six,
   ``PsiQ2.LinearSieveConst.FF_eq_sieveF0,
   ``PsiQ2.LinearSieveConst.ff_eq_sieveSmallF0]

/-- Headline theorems added in Brief 80, the five deliverables in order. All are
unconditional and assume no named hypothesis; they are the fourth stage of the proof of
`linearSieve_obligation`, which stays open. -/
def headlineTheoremsBrief80 : List Name :=
  headlineTheoremsBrief80D1 ++ headlineTheoremsBrief80D2 ++ headlineTheoremsBrief80D3 ++
    headlineTheoremsBrief80D4 ++ headlineTheoremsBrief80D5

/-- The audit over the headline theorems of Briefs 68–80. -/
elab "#obligation_audit_through80" : command =>
  runObligationAudit (headlineTheorems ++ headlineTheoremsLater ++ headlineTheoremsBrief70 ++
    headlineTheoremsBrief71 ++ headlineTheoremsBrief72 ++ headlineTheoremsBrief73 ++
    headlineTheoremsBrief74 ++ headlineTheoremsBrief75 ++ headlineTheoremsBrief76 ++
    headlineTheoremsBrief77 ++ headlineTheoremsBrief78 ++ headlineTheoremsBrief79 ++
    headlineTheoremsBrief80)

end PsiQ2.ObligationAudit
