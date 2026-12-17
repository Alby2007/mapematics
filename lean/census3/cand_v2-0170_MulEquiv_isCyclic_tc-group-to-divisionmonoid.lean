import Mathlib
set_option maxErrors 1000000
open Polynomial
open scoped Quaternion

-- TAG: TIER1-EXACT
example : ∀ {G : Type u_2} {G' : Type u_3} [inst : DivisionMonoid G] [inst_1 : Group G'] (e : G ≃* G'), IsCyclic G ↔ IsCyclic G' := by
  exact?

-- TAG: TIER1-AESOP
example : ∀ {G : Type u_2} {G' : Type u_3} [inst : DivisionMonoid G] [inst_1 : Group G'] (e : G ≃* G'), IsCyclic G ↔ IsCyclic G' := by
  aesop
