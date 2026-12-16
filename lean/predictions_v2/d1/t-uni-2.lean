import Mathlib

theorem isunit_inv {R : Type*} [Ring R] {x : R} (hx : IsUnit x) :
    ∃ y : R, x * y = 1 ∧ y * x = 1 ∧ IsUnit y := by exact?
