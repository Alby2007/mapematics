import Mathlib

theorem quotient_mk_eq_zero_iff {R : Type*} [Ring R] (I : Ideal R) [I.IsTwoSided] (x : R) :
    Ideal.Quotient.mk I x = 0 ↔ x ∈ I := by exact?
