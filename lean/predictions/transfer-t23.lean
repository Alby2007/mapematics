import Mathlib

set_option maxHeartbeats 800000 in
theorem check_transfer_t23 : ∀ {G : Type u_1} [inst : Group G] {H₁ H₂ : Subring G}, ⁅H₁, H₂⁆ = ⊥ ↔ H₁ ≤ Subring.center ↑H₂ := by
  exact?
