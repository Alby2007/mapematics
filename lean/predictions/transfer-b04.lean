import Mathlib

set_option maxHeartbeats 800000 in
theorem check_transfer_b04 : ∀ {R : Type u} [inst : Semiring R] (a : R), (Polynomial.C a * minpoly).degree ≤ 1 := by
  exact?
