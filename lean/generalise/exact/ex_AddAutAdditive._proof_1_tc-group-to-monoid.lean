import Mathlib

-- @@AddAutAdditive._proof_1|tc-group-to-monoid
example : ∀ (G : Type*) [inst : Monoid G] (x x_1 : AddAut (Additive G)),
  MulEquiv.toAdditive.symm.toFun (x + x_1) = MulEquiv.toAdditive.symm.toFun (x + x_1) := by exact?
