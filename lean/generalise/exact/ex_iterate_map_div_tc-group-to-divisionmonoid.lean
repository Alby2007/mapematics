import Mathlib

-- @@iterate_map_div|tc-group-to-divisionmonoid
example : ∀ {M : Type*} {F : Type*} [inst : DivisionMonoid M] [inst_1 : FunLike F M M] [MonoidHomClass F M M] (f : F) (n : ℕ)
  (x y : M), (⇑f)^[n] (x / y) = (⇑f)^[n] x / (⇑f)^[n] y := by exact?
