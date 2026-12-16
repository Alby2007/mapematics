import Mathlib

-- @@MulAut.conj|tc-group-to-divisionmonoid
example : {G : Type*} → [inst : DivisionMonoid G] → G →* MulAut G := by aesop?
