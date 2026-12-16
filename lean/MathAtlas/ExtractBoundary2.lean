import Mathlib

open Lean Elab Command Meta

/-- Brief 7 A1: supplementary extraction of types for boundary nodes referenced
in in-scope types or aligned as realizations. Same row format as ExtractFields,
so the postprocessor can merge them. Generated — do not edit the name list by
hand; regenerate from cache/boundary_targets.json. -/

def boundaryNames : Array String := #[
  "Module.Basis.dualBasis",
  "isCyclic_subgroup_units",
]

run_cmd liftTermElabM do
  let env ← getEnv
  let outPath := (← IO.getEnv "MATHATLAS_OUT").getD "../data/mathlib_fields1/boundary_types2.jsonl"
  let handle ← IO.FS.Handle.mk outPath .write
  let mut written := 0
  let mut missing := 0
  for s in boundaryNames do
    let name := s.toName
    match env.find? name with
    | none => missing := missing + 1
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
        ("flags", Json.arr (flags.map Json.str))
      ]
      handle.putStrLn row.compress
      written := written + 1
  IO.eprintln s!"boundary extraction: wrote {written} types, {missing} names unresolved"
