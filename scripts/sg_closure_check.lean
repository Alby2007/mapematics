import PsiQ2.SophieGermain.AllX
import PsiQ2.SophieGermain.AllX40
import PsiQ2.SophieGermain.AllX41
import PsiQ2.SophieGermain.AllX42
import PsiQ2.SophieGermain.RefinedTail
import PsiQ2.SophieGermain.RefinedTail42

/-!
Proof-term dependency closure for the all-range Sophie Germain endpoints.

Walks, transitively, the types and proof terms (`thmInfo`/`defnInfo`/`opaqueInfo`
values) of every constant reachable from each endpoint, and reports whether any
of the Brief 34 fallback names below are still reachable.  For any forbidden
name that is reachable, the shortest dependency path (endpoint → … → forbidden
name) is printed, so a failure is actionable.

Run from the `lean/` directory:

    lake env lean ../scripts/sg_closure_check.lean

Each line `CLOSURE_RESULT <endpoint> OK` is the pass condition; `check.sh`
asserts that no line `CLOSURE_RESULT ... FAIL` appears.
-/

open Lean

/-- The value of a constant, including theorem proof terms (which
`ConstantInfo.value?` does not expose). -/
def proofValue? : ConstantInfo → Option Expr
  | .thmInfo v => some v.value
  | .defnInfo v => some v.value
  | .opaqueInfo v => some v.value
  | _ => none

/-- Breadth-first walk over the constants occurring in types and proof terms.
Returns every reachable constant (in first-visit order) and, for each non-root
constant, the constant it was first reached from.  Because the search is
breadth-first, parent chains are shortest dependency paths. -/
def computeClosure (env : Environment) (root : Name) : Array Name × Array (Name × Name) :=
  Id.run do
    let mut seen : NameSet := {}
    let mut parent : Array (Name × Name) := #[]
    let mut queue : Array Name := #[root]
    let mut qi := 0
    seen := seen.insert root
    while qi < queue.size do
      let n := queue[qi]!
      qi := qi + 1
      match env.find? n with
      | none => pure ()
      | some ci =>
          let mut cs := ci.type.getUsedConstants.toList
          match proofValue? ci with
          | some v => cs := cs ++ v.getUsedConstants.toList
          | none => pure ()
          for m in cs do
            unless seen.contains m do
              seen := seen.insert m
              parent := parent.push (m, n)
              queue := queue.push m
    (queue, parent)

/-- The shortest dependency path from the root to `target`, root first. -/
partial def dependencyPath (parent : Array (Name × Name)) (target : Name) : List Name :=
  match parent.find? (fun p => p.1 == target) with
  | none => [target]
  | some (_, src) => dependencyPath parent src ++ [target]

/-- The Brief 34 fallback names that must leave the proof-term closure of the
all-range endpoints. -/
def forbiddenNames : List Name :=
  [``PsiQ2.integral_four_log_div_le_tail,
   ``PsiQ2.integral_log_div_self,
   ``PsiQ2.sgHIccSum_two_pow32_base,
   ``PsiQ2.truncatedSelbergDenominator_ge_log_sq_div_four_sub_log,
   ``PsiQ2.sg160_denominator_ge_224_1000_log_sq]

/-- The all-range endpoints to check. -/
def endpoints : List Name :=
  [``PsiQ2.piSG_le_100_of_two_le,
   ``PsiQ2.piSG_le_110_of_two_le,
   ``PsiQ2.piSG_le_150_of_two_le,
   ``PsiQ2.piSG_le_200_of_two_le,
   ``PsiQ2.piSG_le_84_of_two_le,
   ``PsiQ2.piSG_le_40_of_two_pow99_le,
   ``PsiQ2.piSG_le_64_of_two_le,
   ``PsiQ2.piSG_le_59_of_two_le,
   ``PsiQ2.piSG_le_60_of_two_le,
   ``PsiQ2.piSG_le_70_of_two_le,
   ``PsiQ2.piSG_le_80_of_two_le,
   ``PsiQ2.piSG_le_30_of_two_pow99_le,
   ``PsiQ2.piSG_le_28_of_two_pow160_le,
   ``PsiQ2.piSG_le_46_of_two_le,
   ``PsiQ2.piSG_le_50_of_two_le,
   ``PsiQ2.piSG_le_55_of_two_le,
   ``PsiQ2.piSG_le_28_of_two_pow99_le,
   ``PsiQ2.piSG_le_28_of_two_pow160_le_family]

#eval show MetaM Unit from do
  let env ← getEnv
  for ep in endpoints do
    let (all, parent) := computeClosure env ep
    let mut project := 0
    for n in all do
      if (`PsiQ2).isPrefixOf n then
        project := project + 1
    IO.println s!"CLOSURE_SIZE {ep} total={all.size} project={project}"
    let mut failed := false
    for bad in forbiddenNames do
      if (parent.find? (fun p => p.1 == bad)).isSome || bad == ep then
        failed := true
        IO.println s!"FORBIDDEN_REACHABLE {ep} {bad}"
        let path := dependencyPath parent bad
        IO.println s!"PATH {String.intercalate " -> " (path.map toString)}"
      else
        IO.println s!"ABSENT {ep} {bad}"
    IO.println s!"CLOSURE_RESULT {ep} {if failed then "FAIL" else "OK"}"
