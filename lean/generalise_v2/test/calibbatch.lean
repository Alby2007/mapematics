import Mathlib

-- CANDIDATE calib-true
example : ∀ {G : Type*} [inst : Monoid G] (a : G), a * 1 = a := by
  exact?

-- CANDIDATE calib-false
example : ∀ {G : Type*} [inst : Monoid G] (a b : G), a * b = b * a := by
  exact?
