import Mathlib

-- TIER1-EXACT
example : ∀ {R : Type u} {a : R} [inst : Ring R] {p : Polynomial R},
  Polynomial.X - Polynomial.C a ∣ p - Polynomial.C (Polynomial.eval a p) := by
  exact?

-- TIER1-AESOP
example : ∀ {R : Type u} {a : R} [inst : Ring R] {p : Polynomial R},
  Polynomial.X - Polynomial.C a ∣ p - Polynomial.C (Polynomial.eval a p) := by
  aesop

-- TIER2 Matrix (Fin 2) (Fin 2) (ZMod 2)
example : {a : Matrix (Fin 2) (Fin 2) (ZMod 2)} [inst : Ring Matrix (Fin 2) (Fin 2) (ZMod 2)] {p : Polynomial Matrix (Fin 2) (Fin 2) (ZMod 2)},
  Polynomial.X - Polynomial.C a ∣ p - Polynomial.C (Polynomial.eval a p) := by decide

-- TIER2-SKIP subtype of Matrix (Fin 2) (Fin 2) (ZMod 2): type not mechanically insertable