import Mathlib

-- @@FixedPoints.toAlgAutMulEquiv|tc-group-to-monoid
example : (G : Type*) →
  (F : Type*) →
    [inst : Monoid G] →
      [inst_1 : Field F] →
        [inst_2 : MulSemiringAction G F] → [Finite G] → [FaithfulSMul G F] → G ≃* Gal(F/↥(FixedPoints.subfield G F)) := by aesop?
