import Mathlib

theorem ringhom_range_subring {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :
    ∃ (s : Subring S), ∀ y, y ∈ s ↔ ∃ x, f x = y := by exact?
