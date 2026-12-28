import PsiQ2.Audit.ObligationAuditGt17

/-!
Runs the Brief 68 obligation audit, extended in Brief 69 to the headline
theorems of `Audit/ObligationAuditLater.lean` and in Brief 70 to those of
`Audit/ObligationAuditRun.lean`, in Brief 71 to those of
`Audit/ObligationAuditBrief71.lean`, in Brief 72 to those of
`Audit/ObligationAuditBrief72.lean`, in Brief 73 to those of
`Audit/ObligationAuditBrief73.lean`, in Brief 74 to those of
`Audit/ObligationAuditBrief74.lean`, in Brief 75 to those of
`Audit/ObligationAuditBrief75.lean`, in Brief 76 to those of
`Audit/ObligationAuditBrief76.lean`, in Brief 77 to those of
`Audit/ObligationAuditBrief77.lean`, in Brief 78 to those of
`Audit/ObligationAuditBrief78.lean`, in Brief 79 to those of
`Audit/ObligationAuditBrief79.lean`, in Brief 80 to those of
`Audit/ObligationAuditBrief80.lean` and in gt-brief-02 to the odd-order
Herzog–Longobardi–Maj headline of `Audit/ObligationAuditGt02.lean`,
through gt-brief-07 to the `7/11` headlines of `Audit/ObligationAuditGt07.lean`,
in gt-brief-12 to the second-family witness endpoints of
`Audit/ObligationAuditGt12.lean` and in gt-brief-14 to the sharp theorem for
every odd prime `q` of `Audit/ObligationAuditGt14.lean`. From the `lean/` directory:

    lake env lean ../scripts/obligation_audit.lean

`check.sh` compares the output with `PsiQ2/OBLIGATIONS_baseline.txt`.
-/

#obligation_audit_gt17
