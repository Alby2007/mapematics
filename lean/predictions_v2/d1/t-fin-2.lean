import Mathlib

theorem finite_domain_units_cyclic {R : Type*} [CommRing R] [IsDomain R] [Finite R] :
    IsCyclic Rˣ := by exact?
