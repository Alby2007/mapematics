import Mathlib

set_option maxHeartbeats 800000 in
theorem check_transfer_t19 : ∀ {R : Type u} [inst : CommRing R] [NoZeroDivisors R] [CharZero R] {f g : Polynomial R},
  f ≠ 0 → f ∣ Polynomial.derivative f * g → ∀ {a : R}, f.IsRoot a → g.IsRoot a := by
  exact?
