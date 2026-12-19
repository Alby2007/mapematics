#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."

echo "== scanning non-blueprint files for forbidden proof artifacts =="
bad=0
for file in PsiQ2/*.lean PsiQ2/*/*.lean; do
  [ -e "$file" ] || continue
  base="$(basename "$file")"
  if [ "$base" = "Blueprint.lean" ]; then
    continue
  fi
  if grep -En '\b(sorry|admit|axiom|native_decide|implemented_by|unsafe)\b|debug\.skipKernelTC' "$file"; then
    echo "forbidden artifact in $file" >&2
    bad=1
  fi
done
if [ "$bad" -ne 0 ]; then
  exit 1
fi

echo "== checking that Blueprint is not imported =="
if grep -RInE '^[[:space:]]*import[[:space:]]+PsiQ2\.Blueprint\b' \
    PsiQ2.lean PsiQ2 --exclude=Blueprint.lean; then
  echo "PsiQ2.Blueprint must not be imported" >&2
  exit 1
fi

echo "== building the complete PsiQ2 library, including Blueprint as a separate module =="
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
"$LAKE" build

echo "== checking frozen PsiQ2 statement fingerprint =="
bash PsiQ2/fingerprint.sh > .lake/psiq2-fingerprint-current.txt
python3 - PsiQ2/FINGERPRINT_brief21.txt .lake/psiq2-fingerprint-current.txt <<'PY'
import sys

def parse(path):
    text = open(path, encoding="utf-8").read().replace("\r\n", "\n")
    records = {}
    name = None
    buf = []
    for lineno, line in enumerate(text.split("\n"), 1):
        if line.startswith("@@DECL "):
            if name is not None:
                raise SystemExit(f"{path}:{lineno}: nested declaration record")
            name = line[len("@@DECL "):]
            if not name:
                raise SystemExit(f"{path}:{lineno}: empty declaration name")
            buf = []
        elif line == "@@END":
            if name is None:
                raise SystemExit(f"{path}:{lineno}: end marker outside declaration record")
            if name in records:
                raise SystemExit(f"{path}:{lineno}: duplicate declaration {name}")
            records[name] = "\n".join(buf)
            name = None
            buf = []
        elif name is not None:
            buf.append(line)
    if name is not None:
        raise SystemExit(f"{path}: unterminated declaration record {name}")
    return records

baseline = parse(sys.argv[1])
current = parse(sys.argv[2])
failures = []
for name, expected in baseline.items():
    if name not in current:
        failures.append(f"missing declaration: {name}")
    elif current[name] != expected:
        failures.append(f"changed type: {name}")
if failures:
    for failure in failures:
        print(failure, file=sys.stderr)
    print("PsiQ2 statement fingerprint mismatch", file=sys.stderr)
    sys.exit(1)
print(f"fingerprint: {len(baseline)} frozen statements unchanged; {len(current)} current entries")
PY

echo "== running axiom audit =="
"$LAKE" env lean PsiQ2/AxiomAudit.lean > .lake/psiq2-axiom-audit.out
cat .lake/psiq2-axiom-audit.out
python3 - .lake/psiq2-axiom-audit.out <<'PY'
import re
import sys

path = sys.argv[1]
text = open(path, encoding="utf-8").read()
pattern = re.compile(r"'([^']+)' depends on axioms: \[(.*?)\]", re.S)
entries = list(pattern.finditer(text))
if not entries:
    print("unexpected axiom audit output", file=sys.stderr)
    sys.exit(1)
residue = pattern.sub("", text)
if residue.strip():
    print("unexpected axiom audit output", file=sys.stderr)
    sys.exit(1)
allowed = {"propext", "Classical.choice", "Quot.sound"}
for match in entries:
    axioms = {" ".join(part.split()) for part in match.group(2).split(",")}
    if not axioms <= allowed:
        print("unexpected axiom audit output", file=sys.stderr)
        sys.exit(1)
PY

echo "PsiQ2 integrity checks passed"
