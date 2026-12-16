import Mathlib

-- @@MulAction.orbitRel|tc-group-to-divisionmonoid
example : (G : Type*) → (α : Type*) → [inst : DivisionMonoid G] → [MulAction G α] → Setoid α := by exact?
