import Mathlib

theorem ringiso_symm {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    ∃ (e2 : S ≃+* R), ∀ x y, e2 (e x) = x ∧ e (e2 y) = y := by exact?
