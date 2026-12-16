import Mathlib

-- @@FixedPoints.isIntegral|tc-finite-drop
example : ∀ (G : Type*) [inst : Group G] (F : Type v) [inst_1 : Field F] [inst_2 : MulSemiringAction G F] (x : F),
  IsIntegral (↥(FixedPoints.subfield G F)) x := by exact?
