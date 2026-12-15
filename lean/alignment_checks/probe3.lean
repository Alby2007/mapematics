import MathAtlas.GroupUmbrella

theorem probe_direct (G : Type*) [Group G] [Fintype G] (p : ℕ) [Fact (Nat.Prime p)]
    (h : p ∣ Fintype.card G) : ∃ x : G, orderOf x = p :=
  exists_prime_orderOf_dvd_card p h
