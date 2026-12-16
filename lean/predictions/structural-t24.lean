import Mathlib

set_option maxHeartbeats 800000 in
theorem check_structural_t24 : ∀ (p : ℕ) [h_prime : Fact (Nat.Prime p)] (n : ℕ), n ≠ 0 → Nat.card (Field p n) = p ^ n := by
  exact?
