import Mathlib

-- @@MulAut.conj|tc-group-to-monoid
example : {G : Type*} → [inst : Monoid G] → G →* MulAut G := by exact?
