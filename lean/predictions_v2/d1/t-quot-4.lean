import Mathlib

theorem quotient_mk_ker {R : Type*} [Ring R] (I : Ideal R) [I.IsTwoSided] :
    RingHom.ker (Ideal.Quotient.mk I) = I := by exact?
