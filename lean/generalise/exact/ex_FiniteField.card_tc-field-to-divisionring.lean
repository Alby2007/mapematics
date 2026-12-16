import Mathlib

-- @@FiniteField.card|tc-field-to-divisionring
example : ∀ (K : Type*) [inst : DivisionRing K] [inst_1 : Fintype K] (p : ℕ) [CharP K p], ∃ n, Nat.Prime p ∧ Fintype.card K = p ^ ↑n := by exact?
