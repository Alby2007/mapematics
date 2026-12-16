import Mathlib

-- CONVENTION-FREE counterexample for orderOf_dvd_natCard|tc-group-to-monoid.
-- In the multiplicative monoid of ZMod 3, the element 2 has orderOf exactly 2
-- (2^1 = 2, 2^2 = 1), so no orderOf = 0 convention is involved, and 2 does
-- not divide Nat.card (ZMod 3) = 3.

lemma orderOf_two_zmod3 : orderOf (2 : ZMod 3) = 2 := by
  exact orderOf_eq_prime (by decide) (by decide)

theorem refutation_orderOf_dvd_natCard_convention_free :
    ¬ (∀ (G : Type) (_ : Monoid G) (x : G), orderOf x ∣ Nat.card G) := by
  intro h
  have hdvd := h (ZMod 3) inferInstance 2
  rw [orderOf_two_zmod3] at hdvd
  have hcard : Nat.card (ZMod 3) = 3 := by
    rw [Nat.card_eq_fintype_card]
    exact ZMod.card 3
  rw [hcard] at hdvd
  exact (by decide : ¬ (2 ∣ 3)) hdvd
