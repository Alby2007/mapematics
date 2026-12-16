import Mathlib

-- @@FixedPoints.finrank_eq_card|tc-group-to-divisionmonoid
example : ∀ (G : Type*) (F : Type*) [inst : DivisionMonoid G] [inst_1 : Field F] [inst_2 : MulSemiringAction G F]
  [inst_3 : Fintype G] [FaithfulSMul G F], Module.finrank (↥(FixedPoints.subfield G F)) F = Fintype.card G := by exact?
