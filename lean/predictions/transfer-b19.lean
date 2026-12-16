import Mathlib

set_option maxHeartbeats 800000 in
theorem check_transfer_b19 : ∀ {N : Type u_1} {G : Type u_3} [inst : Group G] [inst_1 : Group N] (φ : G →* RingEquiv N),
  (SemidirectProduct.toGroupExtension φ).rightHom = SemidirectProduct.rightHom := by
  exact?
