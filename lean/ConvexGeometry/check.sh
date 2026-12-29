#!/usr/bin/env bash
# Integrity check for the ConvexGeometry library. Run from anywhere.
set -euo pipefail

cd "$(dirname "$0")/.."

echo "== scanning for forbidden proof artifacts =="
bad=0
for file in ConvexGeometry/*.lean; do
  if grep -En '\b(sorry|admit|axiom|native_decide|implemented_by|unsafe)\b|debug\.skipKernelTC' "$file"; then
    echo "forbidden artifact in $file" >&2
    bad=1
  fi
done
if [ "$bad" -ne 0 ]; then
  exit 1
fi

echo "== building the ConvexGeometry library =="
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
"$LAKE" build ConvexGeometry

mkdir -p .lake

echo "== axiom audit =="
"$LAKE" env lean ConvexGeometry/AxiomAudit.lean > .lake/convex-axiom-audit.out
cat .lake/convex-axiom-audit.out
python3 - .lake/convex-axiom-audit.out <<'PY'
import re
import sys

text = open(sys.argv[1], encoding="utf-8").read()
pattern = re.compile(r"'([^']+)' depends on axioms: \[(.*?)\]", re.S)
none = re.compile(r"'([^']+)' does not depend on any axioms")
allowed = {"propext", "Classical.choice", "Quot.sound"}
names = []
for match in pattern.finditer(text):
    names.append(match.group(1))
    if not {part.strip() for part in match.group(2).split(",")} <= allowed:
        sys.exit("unexpected axiom in " + match.group(1))
names += none.findall(text)
if none.sub("", pattern.sub("", text)).strip() or len(names) != 5:
    sys.exit("unexpected axiom audit output")
PY

echo "== comparing the statements with STATEMENTS.txt =="
"$LAKE" env lean ConvexGeometry/Statements.lean > .lake/convex-statements.out
if ! diff <(tr -d '\r' < ConvexGeometry/STATEMENTS.txt) <(tr -d '\r' < .lake/convex-statements.out); then
  echo "statements differ from ConvexGeometry/STATEMENTS.txt" >&2
  exit 1
fi

echo "ConvexGeometry integrity checks passed"
