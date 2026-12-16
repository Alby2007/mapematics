import Mathlib

theorem unification_semiconjby_ring_ops {R : Type*} [Ring R] {a x y : R}
    (h : SemiconjBy a x y) (z : R) :
    SemiconjBy (a * z) (x * z) (y * z) ∧ SemiconjBy (a - z) (x - z) (y - z) := by exact?
