import Mathlib

-- TIER1-EXACT
example : ∀ {R : Type u_1} [inst : Ring R] [IsDomain R] {f : Polynomial R} {P : Ideal R},
  P.IsPrime →
    f.leadingCoeff ∉ P →
      (∀ (n : ℕ), ↑n < f.degree → f.coeff n ∈ P) → 0 < f.degree → f.coeff 0 ∉ P ^ 2 → f.IsPrimitive → Irreducible f := by
  exact?

-- TIER1-AESOP
example : ∀ {R : Type u_1} [inst : Ring R] [IsDomain R] {f : Polynomial R} {P : Ideal R},
  P.IsPrime →
    f.leadingCoeff ∉ P →
      (∀ (n : ℕ), ↑n < f.degree → f.coeff n ∈ P) → 0 < f.degree → f.coeff 0 ∉ P ^ 2 → f.IsPrimitive → Irreducible f := by
  aesop

-- TIER2 Matrix (Fin 2) (Fin 2) (ZMod 2)
example : {f : Polynomial Matrix (Fin 2) (Fin 2) (ZMod 2)} {P : Ideal Matrix (Fin 2) (Fin 2) (ZMod 2)},
  P.IsPrime →
    f.leadingCoeff ∉ P →
      (∀ (n : ℕ), ↑n < f.degree → f.coeff n ∈ P) → 0 < f.degree → f.coeff 0 ∉ P ^ 2 → f.IsPrimitive → Irreducible f := by decide

-- TIER2-SKIP subtype of Matrix (Fin 2) (Fin 2) (ZMod 2): type not mechanically insertable