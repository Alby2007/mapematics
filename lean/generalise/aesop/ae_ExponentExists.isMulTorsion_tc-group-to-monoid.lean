import Mathlib

-- @@ExponentExists.isMulTorsion|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G], Monoid.ExponentExists G → IsMulTorsion G := by aesop?
