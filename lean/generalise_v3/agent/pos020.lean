import Mathlib

-- pos 20: finite division ring cardinality — closure through Wedderburn
theorem pos020 (K : Type u_1) [DivisionRing K] [Fintype K] (p : ℕ) [CharP K p] :
    ∃ n : ℕ+, Nat.Prime p ∧ Fintype.card K = p ^ (n : ℕ) := by
  exact @FiniteField.card K (littleWedderburn K) _ p _
