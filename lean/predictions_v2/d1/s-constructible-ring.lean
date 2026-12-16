import Mathlib

theorem structural_fraction_representation {R : Type*} [CommRing R] [IsDomain R]
    (x : FractionRing R) :
    ∃ (a : R) (b : R), b ≠ 0 ∧ x * algebraMap R (FractionRing R) b = algebraMap R (FractionRing R) a := by exact?
