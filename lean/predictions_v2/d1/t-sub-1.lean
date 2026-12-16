import Mathlib

theorem subring_mem_closure_iff {R : Type*} [Ring R] (s : Set R) (x : R) :
    x ∈ Subring.closure s ↔ ∀ (T : Subring R), s ⊆ T → x ∈ T := by exact?
