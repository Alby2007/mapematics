import Mathlib

-- @@Con.subgroup._proof_3|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] (c : Con G), c 1 1 := by aesop?
