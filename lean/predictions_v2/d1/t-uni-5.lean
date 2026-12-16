import Mathlib

theorem unit_mul_left_inj {R : Type*} [Ring R] [IsDomain R] {a : R} (ha : IsUnit a) (x y : R) :
    a * x = a * y → x = y := by exact?
