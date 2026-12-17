import Mathlib

open Polynomial in
theorem pos011 {R : Type u} [Ring R] [IsNoetherianRing R] (I : Ideal (Polynomial R)) (n : ℕ) :
    (I.degreeLE ↑n).FG := by
  classical
  exact isNoetherian_submodule_left.1
    (isNoetherian_of_fg_of_noetherian _ ⟨_, Polynomial.degreeLE_eq_span_X_pow.symm⟩) _
