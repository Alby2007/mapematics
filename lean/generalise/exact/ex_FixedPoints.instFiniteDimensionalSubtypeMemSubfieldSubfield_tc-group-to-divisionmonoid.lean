import Mathlib

-- @@FixedPoints.instFiniteDimensionalSubtypeMemSubfieldSubfield|tc-group-to-divisionmonoid
example : ∀ (G : Type*) [inst : DivisionMonoid G] (F : Type v) [inst_1 : Field F] [inst_2 : MulSemiringAction G F] [Finite G],
  FiniteDimensional (↥(FixedPoints.subfield G F)) F := by exact?
