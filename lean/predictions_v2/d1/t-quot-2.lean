import Mathlib

theorem quotient_mk_surjective {R : Type*} [Ring R] (I : Ideal R) [I.IsTwoSided] :
    Function.Surjective (Ideal.Quotient.mk I) := by exact?
