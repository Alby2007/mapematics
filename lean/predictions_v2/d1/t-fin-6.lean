import Mathlib

theorem finite_ring_prime_subring {R : Type*} [CommRing R] [Finite R] [Nontrivial R]
    (p n : ℕ) [Fact (Nat.Prime p)] (h : Nat.card R = p ^ n) :
    ∃ (S : Subring R), Nat.card S = p := by exact?
