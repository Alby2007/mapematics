import Mathlib

theorem isunit_pow {R : Type*} [Ring R] {x : R} (hx : IsUnit x) (n : ℕ) :
    IsUnit (x ^ n) := by exact?
