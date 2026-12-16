import Mathlib

set_option maxHeartbeats 800000 in
theorem check_transfer_t30 : ∀ (G : Type u_1) [inst : Group G] [Group.IsPerfect G], Subring.center (G ⧸ Subring.center G) = ⊥ := by
  exact?
