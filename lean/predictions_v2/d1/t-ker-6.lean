import Mathlib

theorem ring_mem_ker {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (x : R) :
    x ∈ RingHom.ker f ↔ f x = 0 := by exact?
