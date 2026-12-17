import Mathlib
set_option maxErrors 1000000

-- @@fixture-bad-div
example : ∀ {K : Type u_1} [inst : CommRing K] (f g : Polynomial K), f / g = f / g := by sorry

-- @@fixture-good
example : ∀ {K : Type u_1} [inst : CommRing K] (f : Polynomial K), f = f := by sorry
