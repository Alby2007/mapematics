import Mathlib

lemma pow_two_zmod4_ne_one (n : ℕ) (hn : 0 < n) : (2 : ZMod 4)^n ≠ 1 := by
  rcases n with _|_|k
  · omega
  · decide
  · -- n = k+2: use pow_succ twice — 2^(k+2) = 2^(k+1) * 2, and 2^2 = 0 propagates
    have h2 : (2 : ZMod 4)^2 = 0 := by decide
    have key : (2 : ZMod 4)^(k+2) = 0 := by
      have hpow : (2 : ZMod 4)^(k+2) = (2 : ZMod 4)^2 * (2 : ZMod 4)^k := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, h2, zero_mul]
    rw [key]
    decide

lemma orderOf_two_zmod4 : orderOf (2 : ZMod 4) = 0 := by
  rw [orderOf_eq_zero_iff']
  exact pow_two_zmod4_ne_one

theorem refutation_orderOf_dvd_natCard :
    ¬ (∀ (G : Type) (_ : Monoid G) (x : G), orderOf x ∣ Nat.card G) := by
  intro h
  have hdvd := h (ZMod 4) inferInstance 2
  rw [orderOf_two_zmod4] at hdvd
  have hcard : Nat.card (ZMod 4) = 4 := by
    rw [Nat.card_eq_fintype_card]
    exact ZMod.card 4
  rw [hcard] at hdvd
  exact (by decide : ¬ (0 ∣ 4)) hdvd
