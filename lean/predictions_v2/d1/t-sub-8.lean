import Mathlib

theorem subring_bot_int_image {R : Type*} [Ring R] (x : R) (hx : x ∈ (⊥ : Subring R)) :
    ∃ n : ℤ, x = n := by exact?
