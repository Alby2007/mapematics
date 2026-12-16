import Mathlib

-- t-fin-1 predicts: units of every finite ring form a cyclic group.
-- Counterexample: (ZMod 8)ˣ = {1,3,5,7} — every element squares to 1, so no
-- element can have order 4 = card, but a finite cyclic group always has a
-- generator whose order is the cardinality.

theorem units_zmod8_not_cyclic : ¬ IsCyclic (ZMod 8)ˣ := by
  intro hcyc
  have hsq : ∀ u : (ZMod 8)ˣ, u ^ 2 = 1 := by decide
  have hfcard : Fintype.card ((ZMod 8)ˣ) = 4 := by decide
  have hcard : Nat.card ((ZMod 8)ˣ) = 4 := by rw [Nat.card_eq_fintype_card]; exact hfcard
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod 8)ˣ)
  have horder : orderOf g = Nat.card ((ZMod 8)ˣ) :=
    orderOf_eq_card_of_forall_mem_zpowers hg
  have h4 : orderOf g = 4 := horder.trans hcard
  have hdvd : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one (hsq g)
  have hle : orderOf g ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  rw [h4] at hle
  exact absurd hle (by decide)
