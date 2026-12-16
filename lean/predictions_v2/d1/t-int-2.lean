import Mathlib

theorem subalgebra_inf {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (T U : Subalgebra R S) :
    ∃ (V : Subalgebra R S), ∀ x, x ∈ V ↔ x ∈ T ∧ x ∈ U := by exact?
