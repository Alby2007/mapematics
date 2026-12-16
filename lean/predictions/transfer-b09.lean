import Mathlib

set_option maxHeartbeats 800000 in
theorem check_transfer_b09 : ∀ {R : Type u_1} [inst : Semiring R] [Nontrivial R] (r : R), (Polynomial.X + Polynomial.derivative r).IsMonicOfDegree 1 := by
  exact?
