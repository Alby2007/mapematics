import Mathlib

-- @@FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic|tc-field-to-divisionring
example : ∀ (K : Type*) [inst : DivisionRing K] [inst_1 : Fintype K] (L : Type*) [inst_2 : Field L] [inst_3 : Algebra K L]
  [inst_4 : Finite L], orderOf (FiniteField.frobeniusAlgEquivOfAlgebraic K L) = Module.finrank K L := by exact?
