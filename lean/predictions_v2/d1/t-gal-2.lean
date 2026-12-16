import Mathlib

theorem card_aut_le_finrank_ring {R S : Type*} [CommRing R] [IsDomain R] [CommRing S]
    [Algebra R S] [Module.Free R S] [Module.Finite R S] [Nontrivial S] :
    Nat.card (S ≃ₐ[R] S) ≤ Module.finrank R S ∨ Module.finrank R S = 0 := by exact?
