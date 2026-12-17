import Mathlib

-- TIER1-EXACT
example : ∀ (K : Type u_1) [inst : DivisionRing K] [inst_1 : Fintype K] (L : Type u_3) [inst_2 : Field L] [inst_3 : Algebra K L]
  [inst_4 : Finite L], orderOf (FiniteField.frobeniusAlgEquivOfAlgebraic K L) = Module.finrank K L := by
  exact?

-- TIER1-AESOP
example : ∀ (K : Type u_1) [inst : DivisionRing K] [inst_1 : Fintype K] (L : Type u_3) [inst_2 : Field L] [inst_3 : Algebra K L]
  [inst_4 : Finite L], orderOf (FiniteField.frobeniusAlgEquivOfAlgebraic K L) = Module.finrank K L := by
  aesop
