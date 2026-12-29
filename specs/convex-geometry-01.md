# convex-geometry-01: Radon and Helly numbers of finite convex geometries

**Statement.** In a finite convex geometry with no free set of more than `h` points, every set of `2h` points has a Radon partition. For every `h` the bound is attained.

**What is in Lean.** The inequality, and for `h ≥ 2` the examples attaining it. The example for `h = 1`, and the fact that the size of a largest free set is the Helly number (Jamison-Waldner 1981), are not in Lean. The bound was already known for Carathéodory number at most 2.

**Work.** Port the existing Lean file to a separate library `lean/ConvexGeometry/` without changing any statement, with its own integrity check, and add a short draft note and a README entry. Nothing in `lean/PsiQ2` changes.

**Not done.** No specialist review, and no MathSciNet or zbMATH search.
