import Mathlib

-- @@MulAction.orbitRel|tc-group-to-monoid
example : (G : Type*) → (α : Type*) → [inst : Monoid G] → [MulAction G α] → Setoid α := by exact?
