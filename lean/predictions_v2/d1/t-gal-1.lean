import Mathlib

theorem algaut_group_ring {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] :
    ∃ (_ : Group (S ≃ₐ[R] S)), True := by exact?
