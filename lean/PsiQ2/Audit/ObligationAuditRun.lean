import PsiQ2.Audit.ObligationAuditLater
import PsiQ2.SophieGermain.LowerBound.MoebiusPNT

/-!
# The obligation audit, extended past Brief 69

`headlineTheorems` (Brief 68) and `headlineTheoremsLater` (Brief 69) are pinned by
their briefs' fingerprints. This file makes the audit reusable: `runObligationAudit`
runs the unchanged Brief 68/69 audit over any list of headline theorems, and later
briefs add their headlines in a list of their own. Brief 70's are in
`headlineTheoremsBrief70`; `#obligation_audit_through70` audits all three lists.

`scripts/obligation_audit.lean` runs that command, and `check.sh` compares its output
with `PsiQ2/OBLIGATIONS_baseline.txt`. The file contains programs that read the
environment and print; it proves nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- Headline theorems added in Brief 70: the Prime Number Theorem with log-power error
from Siegel–Walfisz, the Möbius sum bound, the case `κ = −1` of Theorem 13.2, and the
endpoints conditional on Siegel–Walfisz alone. -/
def headlineTheoremsBrief70 : List Name :=
  [``PsiQ2.MoebiusPNT.pntLogPowerError_of_siegelWalfisz,
   ``PsiQ2.MoebiusPNT.moebius_sum_le_of_pnt,
   ``PsiQ2.MoebiusPNT.theorem13_2_case_neg_one_of_pnt,
   ``PsiQ2.MoebiusPNT.theorem13_2_obligation_of_siegelWalfisz,
   ``PsiQ2.MoebiusPNT.corollary13_4_of_siegelWalfisz,
   ``PsiQ2.MoebiusPNT.bombieriVinogradov_of_siegelWalfisz]

/-- The Brief 68 audit, as `#obligation_audit_all` runs it, over the headline theorems
`ts`: every named hypothesis with its machine status, and for each theorem of `ts` its
premises, axioms and dependency closure. -/
def runObligationAudit (ts : List Name) : CommandElabM Unit := do
  let env ← getEnv
  let hyps := namedHypotheses env
  let mut lines : Array String := #[]
  -- the theorems concluding each named hypothesis
  let mut concl : Std.HashMap Name (Array (Name × Array Name × Array String)) := {}
  for (n, ci) in env.constants.toList do
    if inProject n then
      if let .thmInfo t := ci then
        match headConst? (conclusionOf t.type) with
        | some c =>
          if hyps.contains c then
            let others ← liftTermElabM (otherPremisesOf env hyps t.type)
            concl := concl.insert c
              ((concl.getD c #[]).push (n, premisesOf hyps t.type, others))
        | none => pure ()
  for h in hyps.toList do
    let byThms := concl.getD h #[]
    let status :=
      if byThms.isEmpty then "open"
      else if byThms.any (fun p => p.2.1.isEmpty && p.2.2.isEmpty) then "proved"
      else "reduced"
    lines := lines.push s!"HYP {h} | kind={hypKind env h} | status={status}"
    for (t, ps, os) in byThms do
      lines := lines.push
        s!"HYP_CONCLUDED_BY {h} | {t} | premises={showNames ps} | other={showStrs os}"
  -- the headline theorems
  for t in ts do
    match env.find? t with
    | none => lines := lines.push s!"HEADLINE {t} | MISSING"
    | some ci =>
      let ps := premisesOf hyps ci.type
      let os ← liftTermElabM (otherPremisesOf env hyps ci.type)
      let axs ← collectAxioms t
      lines := lines.push
        s!"HEADLINE {t} | premises={showNames ps} | other={showStrs os} | axioms={showNames axs}"
      let clo := projectClosure env t
      let inClo := clo.filter hyps.contains
      let assumed := inClo.filter ps.contains
      let provedOnly := inClo.filter (fun h => !ps.contains h)
      let concluded : NameSet := clo.foldl (init := {}) fun acc c =>
        match env.find? c with
        | some (.thmInfo ti) =>
          match headConst? (conclusionOf ti.type) with
          | some h => acc.insert h
          | none => acc
        | _ => acc
      let inStatements : NameSet := inClo.foldl (init := {}) fun acc h =>
        match env.find? h with
        | some ci' => match valueOf? ci' with
          | some v => v.getUsedConstants.foldl (init := acc) fun a c =>
              if hyps.contains c then a.insert c else a
          | none => acc
        | none => acc
      let notConcluded := provedOnly.filter (fun h => !concluded.contains h)
      let inside := notConcluded.filter inStatements.contains
      let unjustified := notConcluded.filter (fun h => !inStatements.contains h)
      let provedNamed := provedOnly.filter concluded.contains
      lines := lines.push
        s!"HEADLINE_CLOSURE {t} | assumed={showNames assumed} | proved={showNames provedNamed} | inside={showNames inside} | unjustified={showNames unjustified}"
  for l in lines.qsort (· < ·) do
    IO.println l


/-- The audit over the headline theorems of Briefs 68, 69 and 70. -/
elab "#obligation_audit_through70" : command =>
  runObligationAudit (headlineTheorems ++ headlineTheoremsLater ++ headlineTheoremsBrief70)

end PsiQ2.ObligationAudit
