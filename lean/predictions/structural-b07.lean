import Mathlib

set_option maxHeartbeats 800000 in
theorem check_structural_b07 : ∀ (p : ℕ) [h_prime : Fact (Nat.Prime p)] (n : ℕ), n ≠ 0 → Nat.card (MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group p n) = p ^ n := by
  exact?
