import Mathlib

theorem subring_subset_closure {R : Type*} [Ring R] (s : Set R) :
    s ⊆ Subring.closure s := by exact?
