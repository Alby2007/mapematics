import Mathlib

theorem divisionring_mul_inv {D : Type*} [DivisionRing D] {x : D} (hx : x ≠ 0) :
    x * x⁻¹ = 1 := by exact?
