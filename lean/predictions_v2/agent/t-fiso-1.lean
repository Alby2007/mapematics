import Mathlib

theorem first_isomorphism_ring {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) :
    Nonempty ((R ⧸ RingHom.ker f) ≃+* S) :=
  ⟨RingHom.quotientKerEquivOfSurjective hf⟩
