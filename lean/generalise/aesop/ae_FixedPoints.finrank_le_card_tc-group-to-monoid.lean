import Mathlib

-- @@FixedPoints.finrank_le_card|tc-group-to-monoid
example : ∀ (G : Type*) [inst : Monoid G] (F : Type v) [inst_1 : Field F] [inst_2 : MulSemiringAction G F] [inst_3 : Fintype G],
  Module.finrank (↥(FixedPoints.subfield G F)) F ≤ Fintype.card G := by aesop?
