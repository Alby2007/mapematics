import Mathlib

-- @@Con.subgroup._proof_1|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] (c : Con G) {a b : G}, a ∈ {x | c x 1} → b ∈ {x | c x 1} → a * b ∈ {x | c x 1} := by exact?
