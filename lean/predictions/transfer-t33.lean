import Mathlib

set_option maxHeartbeats 800000 in
theorem check_transfer_t33 : ∀ {G : Type u_1} [inst : Group G], Group.IsNilpotent (G ⧸ Subring.center G) → Group.IsNilpotent G := by
  exact?
