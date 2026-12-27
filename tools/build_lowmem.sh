#!/usr/bin/env bash
# Build the Lean library on a machine with little memory.
#
# The two Brief 116 grid files (SwitchedGrid1394, SwitchedGrid748) each need about 4.5 GB
# for the elaborator, and Lake at the pinned version (5.0.0, Lean v4.36.0) has no option to
# limit how many modules it builds at once (checked against `lake build --help` and the Lake
# source in the toolchain: the only job-related field is a job counter). So this script builds
# the heavy modules one at a time, each alone, and then builds everything else with an ordinary
# `lake build`, in which no heavy module remains.
#
# Run from anywhere (Git Bash on Windows, or a Linux shell). It writes only to lean/.lake, like
# `lake build` itself, stops on the first failure, and never touches mathlib's cache. See
# README.md ("Building on a small machine") for the measured memory and timings.
set -euo pipefail

cd "$(dirname "$0")/../lean"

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

# Modules whose elaboration needs more than about 2 GB, built alone and in this order.
HEAVY=(
  PsiQ2.SophieGermain.LowerBound.SwitchedGrid1394
  PsiQ2.SophieGermain.LowerBound.SwitchedGrid748
)

for m in "${HEAVY[@]}"; do
  echo "== building $m alone =="
  "$LAKE" build "$m"
done

echo "== building the rest =="
"$LAKE" build
echo "== done =="
