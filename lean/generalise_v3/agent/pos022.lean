import Mathlib

open Polynomial in
theorem pos022 {R : Type u} [CommRing R] {p : Polynomial R} [NoZeroDivisors R]
    (hp : Irreducible p) (hdeg : p.natDegree ≠ 1) : p.IsRoot = ⊥ := by
  funext a
  simp only [Pi.bot_apply, eq_iff_iff, iff_false]
  intro hroot
  have hdvd : X - C a ∣ p := (dvd_iff_isRoot).2 hroot
  rcases hdvd with ⟨q, rfl⟩
  have hq : IsUnit q := by
    have h2 := hp.isUnit_or_isUnit rfl
    rcases h2 with h2 | h2
    · exfalso
      have hdeg1 : (X - C a : Polynomial R).natDegree = 1 := natDegree_X_sub_C a
      have hu := h2
      sorry
    · exact h2
  have hdeg_q : q.natDegree = 0 := by
    rcases hq with ⟨u, rfl⟩
    sorry
  sorry
