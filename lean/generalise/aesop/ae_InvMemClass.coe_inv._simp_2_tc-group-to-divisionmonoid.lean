import Mathlib

-- @@InvMemClass.coe_inv._simp_2|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] {S : Type*} {H : S} [inst_1 : SetLike S G] [inst_2 : SubgroupClass S G] (x : ↥H),
  (↑x)⁻¹ = ↑x⁻¹ := by aesop?
