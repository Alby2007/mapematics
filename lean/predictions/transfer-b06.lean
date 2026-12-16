import Mathlib

set_option maxHeartbeats 800000 in
theorem check_transfer_b06 : {R : Type u_1} →
  [inst : CommRing R] →
    (x y : R) → (Polynomial R ⧸ Ideal.span {Polynomial.derivative x, Polynomial.X - Polynomial.derivative y}) ≃ₐ[R] R ⧸ Ideal.span {x} := by
  exact?
