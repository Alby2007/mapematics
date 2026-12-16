import Mathlib

theorem quotient_eq_iff_mem {R : Type*} [Ring R] (I : Ideal R) [I.IsTwoSided] (x y : R) :
    Ideal.Quotient.mk I x = Ideal.Quotient.mk I y ↔ x - y ∈ I := by exact?
