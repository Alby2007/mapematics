#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."

echo "== scanning non-blueprint files for forbidden proof artifacts =="
bad=0
for file in PsiQ2/*.lean PsiQ2/*/*.lean PsiQ2/*/*/*.lean; do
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

echo "== checking frozen PsiQ2 statement fingerprints =="
bash PsiQ2/fingerprint.sh > .lake/psiq2-fingerprint-current.txt
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief21.txt .lake/psiq2-fingerprint-current.txt
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief22.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief23.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief24.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief25.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief26.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief27.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief28.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief29.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief30.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief31.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief32.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief33.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief34.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief35.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief36.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief37.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief38.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief39.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief40.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief41.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief42.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief44.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief45.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief47.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief48.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief49.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief50.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief51.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief52.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief53.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief54.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief56.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief57.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief60.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief61.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief62.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief63.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief64.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief65.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief66.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief67.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief68.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief69.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief70.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief71.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief72.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief73.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief74.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief75.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief76.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief77.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief78.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief79.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief80.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief81.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief82.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief83.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief84.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief85.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief86.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief87.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief88.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief89.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief90.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief91.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief92.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief93.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief94.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief95.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief96.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief97.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief98.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief99.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief100.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief101.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief102.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief103.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief104.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief105.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief107.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief108.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief109.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief110.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief112.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief113.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_brief116.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_gtbrief02.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_gtbrief03.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_gtbrief04.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_gtbrief05.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_gtbrief07.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_gtbrief12.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_gtbrief14.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_gtbrief15.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_gtbrief16.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_gtbrief17.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_gtbrief18.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_gtbrief19.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_gtbrief20.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_gtbrief21.txt .lake/psiq2-fingerprint-current.txt --extended
python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_merge.txt .lake/psiq2-fingerprint-current.txt --extended

echo "== running axiom audit =="
"$LAKE" env lean PsiQ2/AxiomAudit.lean > .lake/psiq2-axiom-audit.out
cat .lake/psiq2-axiom-audit.out
python3 - .lake/psiq2-axiom-audit.out <<'PY'
import re
import sys

path = sys.argv[1]
text = open(path, encoding="utf-8").read()
pattern = re.compile(r"'([^']+)' depends on axioms: \[(.*?)\]", re.S)
no_axioms_pattern = re.compile(r"'([^']+)' does not depend on any axioms")
entries = list(pattern.finditer(text))
no_axioms_entries = list(no_axioms_pattern.finditer(text))
if not entries and not no_axioms_entries:
    print("unexpected axiom audit output", file=sys.stderr)
    sys.exit(1)
residue = pattern.sub("", text)
residue = no_axioms_pattern.sub("", residue)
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

echo "== checking the proof-term closure of the all-range endpoints =="
"$LAKE" env lean ../scripts/sg_closure_check.lean > .lake/psiq2-closure-check.out
cat .lake/psiq2-closure-check.out
if grep -q "CLOSURE_RESULT .* FAIL" .lake/psiq2-closure-check.out; then
  echo "forbidden Brief 34 fallback names are reachable from an all-range endpoint" >&2
  exit 1
fi
for ep in 100 110 150 200 84 64 59 60 70 80 46 50 55; do
  if ! grep -q "CLOSURE_RESULT PsiQ2.piSG_le_${ep}_of_two_le OK" .lake/psiq2-closure-check.out; then
    echo "closure check missing or failing for piSG_le_${ep}_of_two_le" >&2
    exit 1
  fi
done
for ep in 40 30 28; do
  if ! grep -q "CLOSURE_RESULT PsiQ2.piSG_le_${ep}_of_two_pow99_le OK" .lake/psiq2-closure-check.out; then
    echo "closure check missing or failing for piSG_le_${ep}_of_two_pow99_le" >&2
    exit 1
  fi
done
if ! grep -q "CLOSURE_RESULT PsiQ2.piSG_le_28_of_two_pow160_le OK" .lake/psiq2-closure-check.out; then
  echo "closure check missing or failing for piSG_le_28_of_two_pow160_le" >&2
  exit 1
fi
if ! grep -q "CLOSURE_RESULT PsiQ2.piSG_le_28_of_two_pow160_le_family OK" .lake/psiq2-closure-check.out; then
  echo "closure check missing or failing for piSG_le_28_of_two_pow160_le_family" >&2
  exit 1
fi

echo "== checking documentation links =="
python3 ../tools/check_doc_links.py
echo "== checking the records against the baseline =="
python3 ../tools/check_records.py
echo "== checking the endpoint map against the baseline =="
python3 ../tools/gen_endpoints.py --check
echo "== checking the fidelity statements against the library (runs Lean) =="
python3 ../tools/gen_fidelity.py --check

echo "== checking the obligation audit against its baseline =="
"$LAKE" env lean ../scripts/obligation_audit.lean > .lake/psiq2-obligations-current.txt
if ! diff -u --strip-trailing-cr PsiQ2/OBLIGATIONS_baseline.txt .lake/psiq2-obligations-current.txt; then
  echo "the obligation audit differs from PsiQ2/OBLIGATIONS_baseline.txt: what a headline theorem assumes has changed; regenerate the baseline deliberately and record why" >&2
  exit 1
fi

echo "PsiQ2 integrity checks passed"
