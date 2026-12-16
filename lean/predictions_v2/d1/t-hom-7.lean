import Mathlib

theorem ringhom_eq_iff {R S : Type*} [Ring R] [Ring S] (f g : R →+* S) :
    f = g ↔ ∀ x, f x = g x := by exact?
