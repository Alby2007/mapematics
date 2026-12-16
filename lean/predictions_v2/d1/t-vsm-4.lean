import Mathlib

theorem submodule_sup_is_submodule {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
    (N P : Submodule R M) :
    ∃ (Q : Submodule R M), ∀ x, x ∈ Q ↔ x ∈ N ⊔ P := by exact?
