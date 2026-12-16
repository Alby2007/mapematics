import Mathlib

theorem module_finrank_self_ring {R : Type*} [Ring R] :
    Module.finrank R R = 1 := by
  classical
  haveI := Module.Basis.singleton (Fin 1) R
  rw [Module.finrank_eq_card_basis (Module.Basis.singleton (Fin 1) R)]
  simp
