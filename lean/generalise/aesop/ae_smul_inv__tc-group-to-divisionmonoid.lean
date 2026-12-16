import Mathlib

-- @@smul_inv'|tc-group-to-divisionmonoid
example : ∀ {M : Type*} {A : Type*} [inst : Monoid M] [inst_1 : DivisionMonoid A] [inst_2 : MulDistribMulAction M A] (r : M) (x : A),
  r • x⁻¹ = (r • x)⁻¹ := by aesop?
