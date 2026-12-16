import Mathlib

theorem ring_pow_add {R : Type*} [Ring R] (x : R) (m n : ℕ) :
    x ^ (m + n) = x ^ m * x ^ n := by exact?
