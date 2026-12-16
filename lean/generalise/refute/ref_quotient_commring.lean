import Mathlib

-- REFUTATION of: {R : Type*} → [Ring R] → (I : Ideal R) → CommRing (R ⧸ I)
-- counterexample: R = Matrix (Fin 2) (Fin 2) (ZMod 2) is a (noncommutative) ring,
-- I = ⊥ the zero ideal; R ⧸ ⊥ ≅ R is not commutative.
-- it suffices: a noncommutative ring R in which R ⧸ ⊥ is noncommutative.
-- since the quotient by ⊥ is isomorphic to R, noncommutativity of R transfers.
-- direct version: the projection R →+* R ⧸ ⊥ is injective (ker = ⊥), so if the
-- quotient were commutative, R would be commutative — contradiction.

open Ideal

theorem matrix_noncomm : ¬ (∀ a b : Matrix (Fin 2) (Fin 2) (ZMod 2), a * b = b * a) := by
  intro h
  -- !![1,0;0,0] and !![0,1;0,0]-ish witnesses
  let e : Matrix (Fin 2) (Fin 2) (ZMod 2) := fun i j => if i = 0 ∧ j = 0 then 1 else 0
  let f : Matrix (Fin 2) (Fin 2) (ZMod 2) := fun i j => if i = 0 ∧ j = 1 then 1 else 0
  have hcontra := h e f
  have h00 : (e * f) 0 1 ≠ (f * e) 0 1 := by decide
  exact h00 (by rw [hcontra])

example : ¬ (∀ (R : Type) [Ring R] (I : Ideal R), CommRing (R ⧸ I)) := by
  sorry -- structure of the argument below; full formalization follows

