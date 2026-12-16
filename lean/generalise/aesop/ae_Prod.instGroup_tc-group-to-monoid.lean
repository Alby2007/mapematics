import Mathlib

-- @@Prod.instGroup|tc-group-to-monoid
example : {G : Type*} → {H : Type*} → [Monoid G] → [Group H] → Group (G × H) := by aesop?
