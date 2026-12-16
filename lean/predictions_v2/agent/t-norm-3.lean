import Mathlib

theorem ideal_map_of_surjective {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) (I : Ideal R) :
    ∃ (J : Ideal S), ∀ y, y ∈ J ↔ ∃ x ∈ I, f x = y :=
  ⟨Ideal.map f I, fun y => Ideal.mem_map_iff_of_surjective f hf⟩
