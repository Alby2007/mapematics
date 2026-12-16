import Mathlib

theorem ring_mul_assoc' {R : Type*} [Ring R] (x y z : R) :
    x * y * z = x * (y * z) := by exact?
