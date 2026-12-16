import Mathlib

theorem ring_mul_left_inj_domain {R : Type*} [Ring R] [IsDomain R] {a : R} (ha : a ≠ 0) (x y : R) :
    a * x = a * y → x = y := by exact?
