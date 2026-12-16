import Mathlib

set_option maxHeartbeats 800000 in
theorem instance_a : ∀ (K : Type u_6) (M : Type u_7) (L : Type u_8) [inst : CommSemiring K] [inst_1 : Semiring M] [inst_2 : Algebra K M]
  [inst_3 : CommRing L] [IsDomain L] [inst_5 : Algebra K L], LinearIndependent L AlgHom.toLinearMap := by
  exact?

theorem instance_b : ∀ (R : Type u) (A : Type v) (B : Type w) [inst : CommSemiring R] [inst_1 : Semiring A] [inst_2 : Algebra R A]
  [inst_3 : CommRing B] [IsDomain B] [inst_5 : Algebra R B], LinearIndependent B AlgHom.toLinearMap := by
  exact?