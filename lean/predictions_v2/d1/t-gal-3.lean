import Mathlib

theorem fixed_set_subalgebra {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (G : Type*) [Group G] [Fintype G] (φ : G →* (S ≃ₐ[R] S)) :
    ∃ (T : Subalgebra R S), ∀ x, x ∈ T ↔ ∀ g : G, (φ g) x = x := by exact?
