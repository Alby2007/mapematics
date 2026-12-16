import Mathlib

-- @@Con.subgroup._proof_2|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] (c : Con G) {x : G}, x ∈ {x | c x 1} → x⁻¹ ∈ {x | c x 1} := by aesop?
