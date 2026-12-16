import Mathlib

theorem quotient_ring_is_ring {R : Type*} [Ring R] (I : Ideal R) [I.IsTwoSided] :
    ∃ (_ : Ring (R ⧸ I)), True := by exact?
