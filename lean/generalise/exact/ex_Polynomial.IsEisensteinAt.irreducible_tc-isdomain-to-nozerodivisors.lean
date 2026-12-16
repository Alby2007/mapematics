import Mathlib

-- @@Polynomial.IsEisensteinAt.irreducible|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type*} [inst : CommRing R] [NoZeroDivisors R] {𝓟 : Ideal R} {f : Polynomial R},
  f.IsEisensteinAt 𝓟 → 𝓟.IsPrime → f.IsPrimitive → 0 < f.natDegree → Irreducible f := by exact?
