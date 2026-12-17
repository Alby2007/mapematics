import Mathlib

-- TIER1-EXACT
example : ∀ (G : Type u) [inst : Monoid G] (F : Type v) [inst_1 : Field F] [inst_2 : MulSemiringAction G F] [inst_3 : Fintype G],
  Module.finrank (↥(FixedPoints.subfield G F)) F ≤ Fintype.card G := by
  exact?

-- TIER1-AESOP
example : ∀ (G : Type u) [inst : Monoid G] (F : Type v) [inst_1 : Field F] [inst_2 : MulSemiringAction G F] [inst_3 : Fintype G],
  Module.finrank (↥(FixedPoints.subfield G F)) F ≤ Fintype.card G := by
  aesop

-- TIER2-SKIP ZMod 2: statement shape not mechanical
-- TIER2-SKIP ZMod 3: statement shape not mechanical
-- TIER2-SKIP ZMod 4: statement shape not mechanical
-- TIER2-SKIP ZMod 6: statement shape not mechanical
-- TIER2-SKIP ZMod 8: statement shape not mechanical