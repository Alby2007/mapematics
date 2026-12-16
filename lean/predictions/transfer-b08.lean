import Mathlib

set_option maxHeartbeats 800000 in
theorem check_transfer_b08 : ∀ (R : Type u_1) [inst : CommRing R] [inst_1 : Invertible 2] (n : ℤ),
  Polynomial.Chebyshev.C R n = 2 * (Polynomial.Chebyshev.T R n).comp (Polynomial.derivative ⅟2 * Polynomial.X) := by
  exact?
