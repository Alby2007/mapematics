import Mathlib

set_option maxHeartbeats 800000 in
theorem check_transfer_b17 : ∀ {A : Type u_1} {B : Type u_2} [inst : CommRing A] [inst_1 : Ring B] [inst_2 : Algebra A B] {x : B} [Nontrivial A],
  IsIntegral A x → Polynomial.IsRoot A x ≠ 0 := by
  exact?
