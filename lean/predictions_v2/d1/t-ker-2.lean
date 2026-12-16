import Mathlib

theorem ring_ker_eq_top_iff {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :
    RingHom.ker f = ⊤ ↔ ∀ x, f x = 0 := by exact?
