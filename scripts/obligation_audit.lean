import PsiQ2.Audit.ObligationAudit

/-!
Runs the Brief 68 obligation audit. From the `lean/` directory:

    lake env lean ../scripts/obligation_audit.lean

`check.sh` compares the output with `PsiQ2/OBLIGATIONS_baseline.txt`.
-/

#obligation_audit
