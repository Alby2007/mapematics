#!/usr/bin/env bash
# Run every Lean integrity check in the repository.
set -euo pipefail

cd "$(dirname "$0")"

bash PsiQ2/check.sh
bash ConvexGeometry/check.sh
