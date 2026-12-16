import Mathlib

set_option maxHeartbeats 800000 in
theorem check_transfer_t09 : ∀ {G : Type u_1} {H : Type u_2} [inst : Group G] [inst_1 : Group H],
  Subring.center (G × H) = (Subring.center G).prod (Subring.center H) := by
  exact?
