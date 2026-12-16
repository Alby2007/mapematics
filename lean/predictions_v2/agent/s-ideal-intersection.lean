import Mathlib

theorem structural_ideal_sInter {R : Type*} [Ring R] (s : Set (Ideal R)) (hs : s.Nonempty) :
    ∃ (K : Ideal R), ∀ x, x ∈ K ↔ ∀ I ∈ s, x ∈ I :=
  ⟨sInf s, fun x => Ideal.mem_sInf⟩
