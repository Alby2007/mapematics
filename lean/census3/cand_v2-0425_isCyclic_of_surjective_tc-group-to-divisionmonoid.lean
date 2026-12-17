import Mathlib
set_option maxErrors 1000000
open Polynomial
open scoped Quaternion

-- TAG: TIER1-EXACT
example : ∀ {G : Type u_2} {G' : Type u_3} [inst : DivisionMonoid G] [inst_1 : Group G'] {F : Type u_4} [hH : IsCyclic G']
  [inst_2 : FunLike F G' G] [MonoidHomClass F G' G] (f : F), Function.Surjective ⇑f → IsCyclic G := by
  exact?

-- TAG: TIER1-AESOP
example : ∀ {G : Type u_2} {G' : Type u_3} [inst : DivisionMonoid G] [inst_1 : Group G'] {F : Type u_4} [hH : IsCyclic G']
  [inst_2 : FunLike F G' G] [MonoidHomClass F G' G] (f : F), Function.Surjective ⇑f → IsCyclic G := by
  aesop
