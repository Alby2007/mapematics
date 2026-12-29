# Lean

Toolchain `leanprover/lean4:v4.36.0`, with mathlib pinned in `lake-manifest.json`.

| directory | what it holds |
| --- | --- |
| `PsiQ2/` | sums of element orders, the Sophie Germain sieve and analytic track, quandles. Module map: [`PsiQ2/ARCHITECTURE.md`](PsiQ2/ARCHITECTURE.md) |
| `ConvexGeometry/` | the Radon number of a finite convex geometry |
| `MathAtlas/` | the extractor that dumps mathlib declarations for the atlas pipeline |
| other directories | check files written by the atlas pipeline |

`bash check_all.sh` runs every integrity check. `PsiQ2/check.sh` looks for
forbidden proof artifacts, builds the library, compares the frozen statements,
audits axioms and assumptions, and checks the documentation links and records.
`ConvexGeometry/check.sh` does the same kind of check for the convex geometries.

Some modules of the sieve track need about 6 GB of memory to build.
