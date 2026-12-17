import Mathlib

-- pos 39: frobenius order for finite division ring base — closure through Wedderburn
theorem pos039 (K : Type u_1) [DivisionRing K] [Fintype K] (L : Type u_3) [Field L] [Algebra K L]
    [Finite L] :
    orderOf (FiniteField.frobeniusAlgEquivOfAlgebraic K L) = Module.finrank K L := by
  exact @FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic K (littleWedderburn K) _ L _ _ _
