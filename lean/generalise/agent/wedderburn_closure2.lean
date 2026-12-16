import Mathlib

theorem wedderburn_splitting (p : ℕ) [Fact (Nat.Prime p)] (n : ℕ) {K : Type*} [DivisionRing K] [Fintype K]
    [Algebra (ZMod p) K] :
    Fintype.card K = p ^ n → Polynomial.IsSplittingField (ZMod p) K (Polynomial.X ^ p ^ n - Polynomial.X) := by
  intro h
  exact @FiniteField.isSplittingField_of_card_eq p _ n K (littleWedderburn K) _ _ h

theorem wedderburn_frobenius (K : Type*) [DivisionRing K] [Fintype K] (L : Type*) [Field L] [Algebra K L]
    [Finite L] :
    orderOf (FiniteField.frobeniusAlgEquivOfAlgebraic K L) = Module.finrank K L := by
  exact?
