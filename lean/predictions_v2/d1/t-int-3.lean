import Mathlib

theorem subalgebra_finrank_le {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]
    [Module.Free R S] [Module.Finite R S] (T : Subalgebra R S) [Module.Free R T] [Module.Finite R T] :
    Module.finrank R T ≤ Module.finrank R S := by exact?
