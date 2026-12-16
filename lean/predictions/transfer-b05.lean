import Mathlib

set_option maxHeartbeats 800000 in
theorem check_transfer_b05 : ∀ {α : Type u_1} [inst : CommMonoidWithZero α] [WfDvdMonoid α] (a : α),
  a ≠ 0 → (¬IsUnit a ↔ ∃ f, (∀ b ∈ f, Polynomial.Separable b) ∧ f.prod = a ∧ f ≠ ∅) := by
  exact?
