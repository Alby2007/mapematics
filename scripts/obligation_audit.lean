import PsiQ2.Audit.ObligationAuditAll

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
`Audit/ObligationAuditBrief80.lean`, in Brief 81 to those of
`Audit/ObligationAuditBrief81.lean`, in Brief 82 to those of
`Audit/ObligationAuditBrief82.lean`, in Brief 83 to those of
`Audit/ObligationAuditBrief83.lean`, in Brief 84 to those of
`Audit/ObligationAuditBrief84.lean`, in Brief 85 to those of
`Audit/ObligationAuditBrief85.lean`, in Brief 86 to those of
`Audit/ObligationAuditBrief86.lean`, in Brief 87 to those of
`Audit/ObligationAuditBrief87.lean`, in Brief 88 to those of
`Audit/ObligationAuditBrief88.lean`, in Brief 89 to those of
`Audit/ObligationAuditBrief89.lean`, in Brief 90 to those of
`Audit/ObligationAuditBrief90.lean`, in Brief 91 to those of
`Audit/ObligationAuditBrief91.lean` and in Brief 93 to those of
`Audit/ObligationAuditBrief93.lean` (Brief 92 added none), in Brief 94 to those of
`Audit/ObligationAuditBrief94.lean`, in Brief 95 to those of
`Audit/ObligationAuditBrief95.lean`, in Brief 97 to those of
`Audit/ObligationAuditBrief97.lean` (Brief 96 added none), in Brief 98 to those of
`Audit/ObligationAuditBrief98.lean`, in Brief 99 to those of
`Audit/ObligationAuditBrief99.lean`, in Brief 100 to those of
`Audit/ObligationAuditBrief100.lean`, and in Brief 102 to those of
`Audit/ObligationAuditBrief102.lean` (Brief 101 added none). Brief 104 adds no headline; it
imports `SophieGermain/LowerBound/WellFactorableHyp.lean` so that the inventory of named
hypotheses includes its open obligation `wellFactorableLevel_obligation`. Brief 105 extends it
to the headline theorems of `Audit/ObligationAuditBrief105.lean` (Brief 103 added none), and
Brief 107 to those of `Audit/ObligationAuditBrief107.lean` (Brief 106 added none), Brief 108 to those of
`Audit/ObligationAuditBrief108.lean` and Brief 109 to those of `Audit/ObligationAuditBrief109.lean` and Brief 110 to those of
`Audit/ObligationAuditBrief110.lean`, Brief 111 added none, Brief 112 to those of
`Audit/ObligationAuditBrief112.lean`, and Brief 113 to those of
`Audit/ObligationAuditBrief113.lean`, and Brief 116 to those of
`Audit/ObligationAuditBrief116.lean` (Briefs 114 and 115 added none). From
the `lean/` directory:
The group-theory track (gt-brief-02 to gt-brief-21) kept its own chain, ending in
`Audit/ObligationAuditGt21.lean`. Since the two tracks were merged, `Audit/ObligationAuditAll.lean`
audits the headline theorems of both. From
the `lean/` directory:

    lake env lean ../scripts/obligation_audit.lean

`check.sh` compares the output with `PsiQ2/OBLIGATIONS_baseline.txt`.
-/

#obligation_audit_combined
