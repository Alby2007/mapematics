import Mathlib

theorem ideal_exists_maximal {R : Type*} [Ring R] [Nontrivial R] :
    ∃ (M : Ideal R), M ≠ ⊤ ∧ ∀ I : Ideal R, M ≤ I → I = M ∨ I = ⊤ := by exact?
