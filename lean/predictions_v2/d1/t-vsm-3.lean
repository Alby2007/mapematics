import Mathlib

theorem free_module_finite_basis {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] :
    ∃ (n : ℕ), Nonempty (Module.Basis (Fin n) R M) := by exact?
