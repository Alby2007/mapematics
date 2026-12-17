import Mathlib
set_option maxErrors 1000000
open Polynomial
open scoped Quaternion

-- TAG: TIER1-EXACT
example : ∀ {R : Type u_1} {M : Type u_2} [inst : Ring R] [inst_1 : AddCommGroup M] [inst_2 : _root_.Module R M] (I : Ideal R) [I.IsTwoSided]
  {N : Submodule R M} [Finite (R ⧸ I)] (s : Finset M),
  Submodule.span R ↑s = N →
    (I • N).toAddSubgroup.index ≤ (Submodule.toAddSubgroup I).index ^ s.card * N.toAddSubgroup.index := by
  exact?

-- TAG: TIER1-AESOP
example : ∀ {R : Type u_1} {M : Type u_2} [inst : Ring R] [inst_1 : AddCommGroup M] [inst_2 : _root_.Module R M] (I : Ideal R) [I.IsTwoSided]
  {N : Submodule R M} [Finite (R ⧸ I)] (s : Finset M),
  Submodule.span R ↑s = N →
    (I • N).toAddSubgroup.index ≤ (Submodule.toAddSubgroup I).index ^ s.card * N.toAddSubgroup.index := by
  aesop
