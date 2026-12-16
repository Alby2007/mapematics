import Mathlib

-- @@FiniteField.frobeniusAlgEquivOfAlgebraic|tc-field-to-divisionring
example : (K : Type*) →
  [inst : DivisionRing K] →
    [Fintype K] → (L : Type*) → [inst_2 : Field L] → [inst_3 : Algebra K L] → [Algebra.IsAlgebraic K L] → Gal(L/K) := by exact?
