import Mathlib

theorem ring_ker_le_comap {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (I : Ideal S) :
    RingHom.ker f ≤ Ideal.comap f I := by exact?
