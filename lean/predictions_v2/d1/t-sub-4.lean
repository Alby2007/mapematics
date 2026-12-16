import Mathlib

theorem subring_closure_singleton_mem {R : Type*} [Ring R] (x : R) (n : ℕ) :
    x ^ n ∈ Subring.closure {x} := by exact?
