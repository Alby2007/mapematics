import Mathlib

open Polynomial in
theorem pos017 {R : Type u} {a : R} [CommRing R] {p : Polynomial R} (h : p.IsRoot a) :
    (Polynomial.X - Polynomial.C a) * (p / (Polynomial.X - Polynomial.C a)) = p := by
  have hm := mul_divByMonic_eq_iff_isRoot (p := p) (a := a)
  sorry
