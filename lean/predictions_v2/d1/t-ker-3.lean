import Mathlib

theorem ring_ker_id (R : Type*) [Ring R] :
    RingHom.ker (RingHom.id R) = ⊥ := by exact?
