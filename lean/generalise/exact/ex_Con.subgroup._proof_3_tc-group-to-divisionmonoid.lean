import Mathlib

-- @@Con.subgroup._proof_3|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] (c : Con G), c 1 1 := by exact?
