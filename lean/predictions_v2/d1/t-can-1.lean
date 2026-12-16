import Mathlib

theorem quotient_mk_is_ringhom {R : Type*} [Ring R] (I : Ideal R) [I.IsTwoSided] :
    ∃ (f : R →+* (R ⧸ I)), ∀ x, f x = Ideal.Quotient.mk I x := by exact?
