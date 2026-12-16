import Mathlib

-- @@Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type*} [inst : CommRing R] {K : Type*} [inst_1 : Field K] [inst_2 : Algebra R K] [IsFractionRing R K]
  [NoZeroDivisors R] [IsGCDMonoid R] {p : Polynomial R},
  p.IsPrimitive → (Irreducible p ↔ Irreducible (Polynomial.map (algebraMap R K) p)) := by exact?
