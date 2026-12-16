import Mathlib

theorem ideal_inter_is_ideal {R : Type*} [Ring R] (I J : Ideal R) :
    ∃ (K : Ideal R), ∀ x, x ∈ K ↔ x ∈ I ∧ x ∈ J := by exact?
