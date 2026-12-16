import Mathlib

theorem ideal_comap_is_ideal {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (J : Ideal S) :
    ∃ (I : Ideal R), ∀ x, x ∈ I ↔ f x ∈ J := by exact?
