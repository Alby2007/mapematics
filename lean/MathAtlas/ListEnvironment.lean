import Mathlib

open Lean Elab Command

namespace MathAtlasListEnvironment

def emit (env : Environment) : IO Unit := do
  let outPath := (← IO.getEnv "MATHATLAS_ENV_OUT").getD "../data/mathlib/environment_names.jsonl"
  let handle ← IO.FS.Handle.mk outPath .write
  let mut count := 0
  for i in [0:env.header.moduleData.size] do
    let module := env.header.moduleNames[i]!
    let data := env.header.moduleData[i]!
    for j in [0:data.constNames.size] do
      let name := data.constNames[j]!
      let row := json% { name: $(name.toString), module: $(module.toString) }
      handle.putStrLn row.compress
      count := count + 1
  IO.eprintln s!"wrote {count} environment names to {outPath}"

end MathAtlasListEnvironment

run_cmd MathAtlasListEnvironment.emit (← getEnv)
