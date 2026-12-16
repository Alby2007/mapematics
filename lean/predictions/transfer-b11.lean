import Mathlib

set_option maxHeartbeats 800000 in
theorem check_transfer_b11 : ∀ {R : Type u} {a : R} [inst : Semiring R] {p : Polynomial R} {ai : R},
  a * ai = 1 → (p * minpoly a).natDegree = p.natDegree := by
  exact?
