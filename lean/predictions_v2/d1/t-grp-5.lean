import Mathlib

theorem ring_inv_exists_division {D : Type*} [DivisionRing D] {x : D} (hx : x ≠ 0) :
    ∃ y : D, x * y = 1 ∧ y * x = 1 := by exact?
