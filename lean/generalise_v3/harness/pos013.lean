import Mathlib

-- TIER1-EXACT
example : ∀ {R : Type u_4} [inst : Ring R] (I : Ideal R) [I.IsTwoSided], IsField (R ⧸ I) → I.IsMaximal := by
  exact?

-- TIER1-AESOP
example : ∀ {R : Type u_4} [inst : Ring R] (I : Ideal R) [I.IsTwoSided], IsField (R ⧸ I) → I.IsMaximal := by
  aesop
