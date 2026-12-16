import Mathlib

-- @@isOfFinOrder_of_finite|tc-finite-drop
example : ∀ {G : Type*} [inst : LeftCancelMonoid G] (x : G), IsOfFinOrder x := by aesop?
