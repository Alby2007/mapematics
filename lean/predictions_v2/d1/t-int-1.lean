import Mathlib

theorem subalgebra_contains_base {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (T : Subalgebra R S) (r : R) :
    algebraMap R S r ∈ T := by exact?
