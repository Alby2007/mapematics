import Mathlib

-- fixture BAD-1: field-division notation on polynomials over a plain CommRing
example : ∀ {K : Type u_1} [inst : CommRing K] (f g : Polynomial K), f / g = f / g := by sorry

-- fixture BAD-2: nonsense reference
example : ∀ {K : Type u_1} [inst : CommRing K] (f : Polynomial K), Polynomial.nonexistentLemma f := by sorry
