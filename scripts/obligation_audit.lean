import PsiQ2.Audit.ObligationAuditLater

/-!
Runs the Brief 68 obligation audit, extended in Brief 69 to the headline
theorems of `Audit/ObligationAuditLater.lean`. From the `lean/` directory:

    lake env lean ../scripts/obligation_audit.lean

`check.sh` compares the output with `PsiQ2/OBLIGATIONS_baseline.txt`.
-/

#obligation_audit_all
