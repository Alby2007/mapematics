import Mathlib

theorem poly_degree_prod_divisionring {D : Type*} [DivisionRing D]
    (p q : Polynomial D) (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).natDegree = p.natDegree + q.natDegree := by exact?
