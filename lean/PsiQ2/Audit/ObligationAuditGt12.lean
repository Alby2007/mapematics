import PsiQ2.Audit.ObligationAuditGt07
import PsiQ2.GeneralQ.WitnessArithmetic

/-!
# The obligation audit, extended to gt-brief-12

gt-brief-12's endpoints are listed here. Because `SecondFamilyWitnessesFrom`
is parameterised, it is not discovered by the frozen Brief-68 audit's closed
`Prop` scan; and the frozen `extraNamedHypotheses` list cannot be edited.
This additive module therefore runs a copy of the unchanged audit with only
its own named-hypothesis set enlarged by `SecondFamilyWitnessesFrom`. No
frozen declaration is changed.

`scripts/obligation_audit.lean` runs `#obligation_audit_gt12`, and
`check.sh` compares its output with `PsiQ2/OBLIGATIONS_baseline.txt`. The
file contains programs that read the environment and print; it proves
nothing.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- The headline theorems of gt-brief-12. The numerical consumption theorem
is included because it is the machine-checked form of the paper's
Proposition 9′; the two sharp endpoints are the frontier theorem and its
explicitly conditional uniform-input wrapper. -/
def headlineTheoremsGt12 : List Name :=
  [``PsiQ2.tau_lt_configMax_of_secondFamilyWitness,
   ``PsiQ2.generalQ_sharp_of_largeFactorWitness,
   ``PsiQ2.generalQ_sharp_of_secondFamilyWitnesses]

/-- The standard named hypotheses together with gt-brief-12's parameterised
uniform witness input. -/
def namedHypothesesGt12 (env : Environment) : NameSet :=
  (namedHypotheses env).insert ``PsiQ2.SecondFamilyWitnessesFrom

/-- The obligation-audit runner with gt-brief-12's additive named-hypothesis
extension. Apart from the named-hypothesis set, this is the same audit logic
as the frozen runner. -/
def runObligationAuditGt12 (ts : List Name) : CommandElabM Unit := do
  let env ← getEnv
  let hyps := namedHypothesesGt12 env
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


/-- The audit over the headline theorems of Briefs 68–80, gt-brief-02,
gt-brief-03, gt-brief-04, gt-brief-05, gt-brief-07, and gt-brief-12. -/
elab "#obligation_audit_gt12" : command =>
  runObligationAuditGt12 (headlineTheorems ++ headlineTheoremsLater ++
    headlineTheoremsBrief70 ++ headlineTheoremsBrief71 ++
    headlineTheoremsBrief72 ++ headlineTheoremsBrief73 ++
    headlineTheoremsBrief74 ++ headlineTheoremsBrief75 ++
    headlineTheoremsBrief76 ++ headlineTheoremsBrief77 ++
    headlineTheoremsBrief78 ++ headlineTheoremsBrief79 ++
    headlineTheoremsBrief80 ++ headlineTheoremsGt02 ++ headlineTheoremsGt03 ++
    headlineTheoremsGt04 ++ headlineTheoremsGt05 ++ headlineTheoremsGt07 ++
    headlineTheoremsGt12)

end PsiQ2.ObligationAudit
