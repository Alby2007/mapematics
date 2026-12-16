import Mathlib

-- @@Prod.instGroup|tc-group-to-divisionmonoid
example : {G : Type*} → {H : Type*} → [DivisionMonoid G] → [Group H] → Group (G × H) := by aesop?
