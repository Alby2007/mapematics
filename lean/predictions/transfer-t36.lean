import Mathlib

set_option maxHeartbeats 800000 in
theorem check_transfer_t36 : {G : Type u_1} →
  {H : Type u_2} → [inst : Group G] → [inst_1 : Group H] → G ≃* H → ↥(Subring.center G) ≃* ↥(Subring.center H) := by
  exact?
