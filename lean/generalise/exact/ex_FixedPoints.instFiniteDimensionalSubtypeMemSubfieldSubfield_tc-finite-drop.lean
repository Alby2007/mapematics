import Mathlib

-- @@FixedPoints.instFiniteDimensionalSubtypeMemSubfieldSubfield|tc-finite-drop
example : ∀ (G : Type*) [inst : Group G] (F : Type v) [inst_1 : Field F] [inst_2 : MulSemiringAction G F],
  FiniteDimensional (↥(FixedPoints.subfield G F)) F := by exact?
