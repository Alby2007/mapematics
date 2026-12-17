import Mathlib

-- pos 7: finite division ring splitting field — closure through Wedderburn's little theorem
theorem pos007 (p : ℕ) [Fact (Nat.Prime p)] (n : ℕ) {K : Type u_1} [DivisionRing K] [Fintype K]
    [Algebra (ZMod p) K] :
    Fintype.card K = p ^ n → Polynomial.IsSplittingField (ZMod p) K (Polynomial.X ^ p ^ n - Polynomial.X) := by
  intro h
  exact @FiniteField.isSplittingField_of_card_eq p _ n K (littleWedderburn K) _ _ h
