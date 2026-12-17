import Mathlib

-- TIER1-EXACT
example : ∀ (F : Type u_1) [inst : CommRing F] (E : Type u_2) [inst_1 : Field E] [inst_2 : Algebra F E] [Finite F]
  [FiniteDimensional F E], ∃ α, F⟮α⟯ = ⊤ := by
  exact?

-- TIER1-AESOP
example : ∀ (F : Type u_1) [inst : CommRing F] (E : Type u_2) [inst_1 : Field E] [inst_2 : Algebra F E] [Finite F]
  [FiniteDimensional F E], ∃ α, F⟮α⟯ = ⊤ := by
  aesop
