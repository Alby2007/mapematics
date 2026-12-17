import Mathlib

-- TIER1-EXACT
example : ∀ {R : Type u} {a : R} [inst : CommRing R] {p : Polynomial R},
  p.IsRoot a → (Polynomial.X - Polynomial.C a) * (p / (Polynomial.X - Polynomial.C a)) = p := by
  exact?

-- TIER1-AESOP
example : ∀ {R : Type u} {a : R} [inst : CommRing R] {p : Polynomial R},
  p.IsRoot a → (Polynomial.X - Polynomial.C a) * (p / (Polynomial.X - Polynomial.C a)) = p := by
  aesop
