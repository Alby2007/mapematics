import Mathlib

set_option maxHeartbeats 800000 in
theorem check_transfer_t31 : ∀ (G : Type u_1) [inst : Group G] [Group.IsPerfect G] {n : ℕ},
  n ≠ 0 → Subring.upperCentralSeries G n = Subring.center G := by
  exact?
