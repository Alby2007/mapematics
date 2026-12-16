import Mathlib

-- @@Set.injOn_iff_map_eq_one|tc-group-to-divisionmonoid
example : ∀ {F : Type*} {G : Type*} {H : Type*} {S : Type*} [inst : DivisionMonoid G] [inst_1 : Group H]
  [inst_2 : FunLike F G H] [MonoidHomClass F G H] (f : F) [inst_4 : SetLike S G] [OneMemClass S G] [MulMemClass S G]
  [InvMemClass S G] (s : S), Set.InjOn ⇑f ↑s ↔ ∀ a ∈ s, f a = 1 → a = 1 := by exact?
