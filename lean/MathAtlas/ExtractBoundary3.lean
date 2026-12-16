import Mathlib

open Lean Elab Command Meta

/-- Brief 8 A1: round-3 supplementary extraction for property-transfer targets
missing from rounds 1-2 (instance types on ZMod/AdjoinRoot, cyclic-group
instances on units and Galois automorphisms). Same row format as
ExtractBoundary2. Names that don't resolve are reported as missing. -/

def boundaryNames3 : Array String := #[
  "ZMod.instField",
  "ZMod.instIsCyclicUnitsInstNeZeroNatInstNeZero",
  "isCyclic_subgroup_units",
  "instIsCyclicUnitsOfFinite",
  "AdjoinRoot.instField",
  "AdjoinRoot.instIsSplittingField",
  "IsGaloisGroup.finiteDimensional",
  "FiniteField.instIsCyclicUnits",
  "isCyclic_units_of_finite",
  "FiniteField.isCyclic_algEquiv",
  "IsCyclic.of_isCyclic_units",
  "intermediateFieldEquivSubgroup",
  "IsGalois.intermediateFieldEquivSubgroup"
]

run_cmd liftTermElabM do
  let env ← getEnv
  let outPath := (← IO.getEnv "MATHATLAS_OUT").getD "../data/mathlib_fields1/boundary_types3.jsonl"
  let handle ← IO.FS.Handle.mk outPath .write
  let mut written := 0
  let mut missing := 0
  for s in boundaryNames3 do
    let name := s.toName
    match env.find? name with
    | none =>
      missing := missing + 1
      IO.println s!"missing: {s}"
    | some info =>
      let module := (env.getModuleFor? name).getD Name.anonymous
      let typeFormat ← Meta.ppExpr info.type
      let mut flags : Array String := #[]
      if Meta.isInstanceCore env name then
        flags := flags.push "instance"
      let kind :=
        if Meta.isInstanceCore env name then "instance"
        else match info with
          | .thmInfo _ => "theorem"
          | _ => "definition"
      let row := Json.mkObj [
        ("name", Json.str name.toString),
        ("module", Json.str module.toString),
        ("kind", Json.str kind),
        ("statement", Json.str typeFormat.pretty),
        ("flags", Json.arr (flags.map Json.str)),
      ]
      handle.putStrLn row.compress
      written := written + 1
  IO.println s!"boundary3 written: {written}, missing: {missing}"
