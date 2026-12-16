import Mathlib

theorem subring_closure_mono {R : Type*} [Ring R] {s t : Set R} (h : s ⊆ t) :
    Subring.closure s ≤ Subring.closure t := by exact?
