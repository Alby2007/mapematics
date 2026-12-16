import Mathlib

-- @@AddMonoid.ExponentExists.of_finite|tc-finite-drop
example : ∀ {G : Type*} [inst : AddLeftCancelMonoid G], AddMonoid.ExponentExists G := by exact?
