import Mathlib

theorem module_end_ring {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] :
    ∃ (_ : Ring (Module.End R M)), True := by exact?
