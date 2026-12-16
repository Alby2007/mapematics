import Mathlib

set_option maxHeartbeats 800000 in
theorem check_transfer_b10 : ∀ {G : Type u} [inst : Group G] (N : Subgroup G) [nN : N.Normal],
  StrictMono fun H => (Subgroup.comap N.subtype H, Subgroup.map (Ideal.Quotient.mk N) H) := by
  exact?
