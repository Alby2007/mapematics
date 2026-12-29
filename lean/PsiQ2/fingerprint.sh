#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."

if command -v lake >/dev/null 2>&1; then
  LAKE=lake
elif [ -x ../.tools/elan-home/bin/lake ]; then
  LAKE=../.tools/elan-home/bin/lake
elif [ -x ../.tools/elan-home/bin/lake.exe ]; then
  LAKE=../.tools/elan-home/bin/lake.exe
else
  echo "lake executable not found" >&2
  exit 1
fi

mkdir -p .lake/psiq2-fingerprint
out=.lake/psiq2-fingerprint/Fingerprint.lean
{
  for file in PsiQ2/*.lean PsiQ2/*/*.lean PsiQ2/*/*/*.lean; do
    [ -e "$file" ] || continue
    module="${file%.lean}"
    module="${module//\//.}"
    case "$module" in
      PsiQ2.Blueprint|PsiQ2.AxiomAudit)
        continue
        ;;
    esac
    printf 'import %s\n' "$module"
  done
  cat <<'LEAN'
open Lean Meta

/-- Compiler-generated auxiliary constants are not part of the public statement
fingerprint.  User-written declarations in this development do not use dotted
names, so these suffixes exactly identify the equation-compiler and `simp`
artifacts nested below user declarations. -/
def psiq2FingerprintIsEquationLemma (part : String) : Bool :=
  part == "eq_def" || part == "eq_unfold" ||
    (part.startsWith "eq_" && (part.drop 3).isNat)

def psiq2FingerprintIsGenerated (s : String) : Bool :=
  s.contains "._proof_" || s.contains "._simp_" ||
    (s.splitOn ".").tail.any psiq2FingerprintIsEquationLemma ||
    s.contains ".congr_simp"

#eval show MetaM Unit from do
  let env ← getEnv
  let mut entries : Array (String × ConstantInfo) := #[]
  for (name, ci) in env.constants.toList do
    if (`PsiQ2).isPrefixOf name && !psiq2FingerprintIsGenerated name.toString then
      entries := entries.push (name.toString, ci)
  entries := entries.insertionSort (fun a b => a.1 < b.1)
  IO.println "# PsiQ2 statement fingerprint"
  IO.println "# pretty printing: width 100, pp.universes=true, pp.explicit=false, pp.notation=true"
  IO.println s!"# entries: {entries.size}"
  withOptions (fun opts =>
      (((opts.setBool `pp.universes true).setBool `pp.explicit false).setBool `pp.notation true)) do
    for (name, ci) in entries do
      let fmt ← ppExpr ci.type
      IO.println s!"@@DECL {name}"
      IO.println (fmt.pretty 100)
      if let some value := ci.value? then
        let vfmt ← ppExpr value
        IO.println "@@VALUE"
        IO.println (vfmt.pretty 100)
        IO.println "@@ENDVALUE"
      if isStructure env ci.name then
        IO.println "@@FIELDS"
        for field in getStructureFieldsFlattened env ci.name (includeSubobjectFields := false) do
          match getProjFnForField? env ci.name field with
          | some projFn =>
              match env.find? projFn with
              | some projInfo =>
                  let ffmt ← ppExpr projInfo.type
                  IO.println s!"@@FIELD {field}"
                  IO.println (ffmt.pretty 100)
                  IO.println "@@ENDFIELD"
              | none =>
                  IO.println s!"@@MISSINGPROJECTION {field} {projFn}"
          | none =>
              IO.println s!"@@MISSINGPROJECTION {field}"
        IO.println "@@ENDFIELDS"
      IO.println "@@END"
LEAN
} > "$out"

"$LAKE" env lean "$out"
