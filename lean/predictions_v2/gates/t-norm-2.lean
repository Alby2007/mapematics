import Mathlib

theorem ideal_absorb_mul {R : Type*} [Ring R] (I : Ideal R) [I.IsTwoSided] (x : R) (hx : x ∈ I) (r : R) :
    r * x ∈ I := by sorry
