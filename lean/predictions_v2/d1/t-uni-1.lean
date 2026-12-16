import Mathlib

theorem isunit_mul {R : Type*} [Ring R] {x y : R} (hx : IsUnit x) (hy : IsUnit y) :
    IsUnit (x * y) := by exact?
