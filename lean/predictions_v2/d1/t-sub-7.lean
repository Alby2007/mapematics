import Mathlib

theorem subring_map_le_iff_le_comap {R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) (s : Subring R) (t : Subring S) :
    s.map f ≤ t ↔ s ≤ t.comap f := by exact?
