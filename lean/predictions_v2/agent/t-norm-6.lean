import Mathlib

theorem ideal_exists_maximal {R : Type*} [Ring R] [Nontrivial R] :
    ∃ (M : Ideal R), M ≠ ⊤ ∧ ∀ I : Ideal R, M ≤ I → I = M ∨ I = ⊤ := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal R
  refine ⟨M, hM.ne_top, fun I hle => ?_⟩
  rcases eq_or_lt_of_le hle with h | h
  · exact Or.inl h.symm
  · exact Or.inr (hM.1.2 I h)
