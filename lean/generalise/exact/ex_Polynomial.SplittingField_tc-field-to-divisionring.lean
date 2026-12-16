import Mathlib

-- @@Polynomial.SplittingField|tc-field-to-divisionring
example : {K : Type v} → [inst : DivisionRing K] → Polynomial K → Type v := by exact?
