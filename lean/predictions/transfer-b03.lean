import Mathlib

set_option maxHeartbeats 800000 in
theorem check_transfer_b03 : ∀ {α : Type u_1} [inst : DecidableEq α] [inst_1 : Fintype α] (g : Equiv.Perm α) (k : ↥(Subring.center {g}))
  (c : ↥g.cycleFactorsFinset), ↑(((Equiv.Perm.OnCycleFactors.toPermHom g) k) c) = ↑k * ↑c * (↑k)⁻¹ := by
  exact?
