import Mathlib

set_option maxHeartbeats 800000 in
theorem check_transfer_b02 : ∀ (A : Type u_1) {B : Type u_2} [inst : CommRing A] [inst_1 : Ring B] [inst_2 : Algebra A B] (x : B) [Subsingleton B],
  Polynomial.X A x = 1 := by
  exact?
