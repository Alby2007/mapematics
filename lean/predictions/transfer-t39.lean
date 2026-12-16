import Mathlib

set_option maxHeartbeats 800000 in
theorem check_transfer_t39 : {G : Type u_1} → [inst : Group G] → (z : G) → [Decidable (∀ (g : G), g * z = z * g)] → Decidable (z ∈ Subring.center G) := by
  exact?
