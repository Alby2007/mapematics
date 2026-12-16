import Mathlib

theorem finite_domain_card_primepow {R : Type*} [CommRing R] [IsDomain R] [Finite R] [Nontrivial R] :
    ∃ (p n : ℕ), Nat.Prime p ∧ n > 0 ∧ Nat.card R = p ^ n := by
  haveI := Fintype.ofFinite R
  haveI := (Finite.isField_of_domain R).toField
  obtain ⟨p, hp, n, hpn, hcard⟩ := FiniteField.card' R
  refine ⟨p, n.val, hpn, n.pos, ?_⟩
  rw [Nat.card_eq_fintype_card]
  exact hcard
