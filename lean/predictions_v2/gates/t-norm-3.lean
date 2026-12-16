import Mathlib

theorem ideal_map_of_surjective {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) (I : Ideal R) [I.IsTwoSided] :
    ∃ (J : Ideal S), ∀ y, y ∈ J ↔ ∃ x ∈ I, f x = y := by sorry
