import PsiQ2.Audit.ObligationAuditBrief72

/-!
Runs the Brief 68 obligation audit, extended in Brief 69 to the headline
theorems of `Audit/ObligationAuditLater.lean` and in Brief 70 to those of
`Audit/ObligationAuditRun.lean`, in Brief 71 to those of
`Audit/ObligationAuditBrief71.lean` and in Brief 72 to those of
`Audit/ObligationAuditBrief72.lean`. From the `lean/` directory:

    lake env lean ../scripts/obligation_audit.lean

`check.sh` compares the output with `PsiQ2/OBLIGATIONS_baseline.txt`.
-/

#obligation_audit_through72
