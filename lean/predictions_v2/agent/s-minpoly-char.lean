import Mathlib

theorem structural_minpoly_char {R : Type*} [CommRing R] (p : ℕ) [Fact (Nat.Prime p)]
    [CharP R p] [Algebra (ZMod p) R] (x : R) (hx : IsAlgebraic (ZMod p) x) :
    ∃ (f : Polynomial (ZMod p)), f.Monic ∧ Polynomial.aeval x f = 0 :=
  ⟨minpoly (ZMod p) x, minpoly.monic hx.isIntegral, minpoly.aeval (ZMod p) x⟩
