import Mathlib

theorem poly_degree_zero_isunit {D : Type*} [DivisionRing D]
    {p : Polynomial D} (h : p.natDegree = 0) (hp : p ≠ 0) :
    IsUnit p := by exact?
