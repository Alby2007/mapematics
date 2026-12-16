import Mathlib

theorem ring_unit_mul_inv {R : Type*} [Ring R] {x : R} (hx : IsUnit x) :
    ∃ y : R, x * y = 1 ∧ y * x = 1 := by exact?
