import Mathlib

-- TIER1-EXACT
example : ∀ {G : Type u_1} [inst : LeftCancelMonoid G] (x : G), IsOfFinOrder x := by
  exact?

-- TIER1-AESOP
example : ∀ {G : Type u_1} [inst : LeftCancelMonoid G] (x : G), IsOfFinOrder x := by
  aesop
