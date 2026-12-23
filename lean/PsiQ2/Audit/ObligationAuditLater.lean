import PsiQ2.Audit.ObligationAudit
import PsiQ2.SophieGermain.LowerBound.MeanValueElementary

/-!
# The obligation audit, extended past Brief 68

Brief 68's `headlineTheorems` (in `Audit/ObligationAudit.lean`) is frozen: the
Brief 68 fingerprint pins its value. Headline theorems added by later briefs
are listed here, in `headlineTheoremsLater`, and the command
`#obligation_audit_all` runs the Brief 68 audit unchanged over both lists. It
reuses every helper of `Audit/ObligationAudit.lean`; only the list of headline
theorems differs from `#obligation_audit`.

`scripts/obligation_audit.lean` runs this command, and `check.sh` compares its
output with `PsiQ2/OBLIGATIONS_baseline.txt`. The file contains programs that
read the environment and print; it proves nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- Headline theorems added after Brief 68. Brief 69: Exercise 14.8 with the constant
linear in `M`, and the case `κ = 0` of Theorem 13.2. -/
def headlineTheoremsLater : List Name :=
  [``PsiQ2.MeanValueElementary.exercise14_8_linear,
   ``PsiQ2.MeanValueElementary.theorem13_2_kappa_zero]

/-- The Brief 68 audit over `headlineTheorems ++ headlineTheoremsLater`. -/
elab "#obligation_audit_all" : command => do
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
  for t in headlineTheorems ++ headlineTheoremsLater do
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

end PsiQ2.ObligationAudit
