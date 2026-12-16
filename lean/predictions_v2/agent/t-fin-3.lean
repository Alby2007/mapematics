import Mathlib

theorem finite_domain_card_primepow {R : Type*} [CommRing R] [IsDomain R] [Finite R] [Nontrivial R] :
    ∃ (p n : ℕ), Nat.Prime p ∧ n > 0 ∧ Nat.card R = p ^ n := by
  haveI := Fintype.ofFinite R
  haveI := (Finite.isField_of_domain R).toField
  obtain ⟨p, hp, n, hpn, hcard⟩ := FiniteField.card' R
  refine ⟨p, n, hpn, ?_, ?_⟩
  · -- n > 0: n = 0 would force card R = 1, contradicting nontriviality
    by_contra hn0
    have hnz : n = 0 := Nat.eq_zero_of_not_pos hn0
    rw [hnz, pow_zero] at hcard
    haveI := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard)
    exact not_nontrivial_of_subsingleton R inferInstance
  · rw [Nat.card_eq_fintype_card]
    exact hcard
