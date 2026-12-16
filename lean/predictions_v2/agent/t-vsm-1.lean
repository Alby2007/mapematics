import Mathlib

theorem ring_module_self_basis {R : Type*} [Ring R] :
    ∃ (b : Module.Basis (Fin 1) R R), True :=
  ⟨Module.Basis.singleton (Fin 1) R, trivial⟩
