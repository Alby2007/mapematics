import Mathlib

set_option maxHeartbeats 800000 in
theorem check_transfer_t32 : ∀ {G : Type u_1} [inst : Group G], Group.nilpotencyClass (G ⧸ Subring.center G) = Group.nilpotencyClass G - 1 := by
  exact?
