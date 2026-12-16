import Mathlib

set_option maxHeartbeats 800000 in
theorem check_transfer_t24 : ∀ {G : Type u_1} [inst : Group G] {g k : G}, k ∈ Subring.center {g} ↔ Commute k g := by
  exact?
