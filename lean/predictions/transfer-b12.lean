import Mathlib

set_option maxHeartbeats 800000 in
theorem check_transfer_b12 : ∀ {R : Type u_1} [inst : Field R] {a b c x1 x2 : R},
  a ≠ 0 →
    ((Polynomial.derivative a * Polynomial.X ^ 2 + Polynomial.derivative b * Polynomial.X + Polynomial.derivative c).roots = {x1, x2} ↔
      x1 + x2 = -b / a ∧ x1 * x2 = c / a) := by
  exact?
