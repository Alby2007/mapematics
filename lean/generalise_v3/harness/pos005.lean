import Mathlib

-- TIER1-EXACT
example : ∀ {R : Type u} [inst : Ring R] [IsDomain R] {𝓟 : Ideal R} {f : Polynomial R},
  f.IsEisensteinAt 𝓟 → 𝓟.IsPrime → f.IsPrimitive → 0 < f.natDegree → Irreducible f := by
  exact?

-- TIER1-AESOP
example : ∀ {R : Type u} [inst : Ring R] [IsDomain R] {𝓟 : Ideal R} {f : Polynomial R},
  f.IsEisensteinAt 𝓟 → 𝓟.IsPrime → f.IsPrimitive → 0 < f.natDegree → Irreducible f := by
  aesop

-- TIER2 Matrix (Fin 2) (Fin 2) (ZMod 2)
example : {𝓟 : Ideal Matrix (Fin 2) (Fin 2) (ZMod 2)} {f : Polynomial Matrix (Fin 2) (Fin 2) (ZMod 2)},
  f.IsEisensteinAt 𝓟 → 𝓟.IsPrime → f.IsPrimitive → 0 < f.natDegree → Irreducible f := by decide

-- TIER2-SKIP subtype of Matrix (Fin 2) (Fin 2) (ZMod 2): type not mechanically insertable