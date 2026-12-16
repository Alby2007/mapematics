import Mathlib

-- @@FixedPoints.toAlgAutMulEquiv|tc-group-to-divisionmonoid
example : (G : Type*) →
  (F : Type*) →
    [inst : DivisionMonoid G] →
      [inst_1 : Field F] →
        [inst_2 : MulSemiringAction G F] → [Finite G] → [FaithfulSMul G F] → G ≃* Gal(F/↥(FixedPoints.subfield G F)) := by exact?
