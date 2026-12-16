import Mathlib

theorem aut_finite_ring_extension {R S : Type*} [CommRing R] [IsDomain R] [CommRing S]
    [Algebra R S] [Module.Free R S] [Module.Finite R S] :
    Finite (S ≃ₐ[R] S) := by exact?
