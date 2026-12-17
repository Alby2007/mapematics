import Mathlib

-- TIER1-EXACT
example : ∀ {ι : Type u'} {R : Type u_2} {M : Type u_4} [inst : Ring R] [inst_1 : AddCommMonoid M] [inst_2 : _root_.Module R M]
  {v : ι → M} [inst_3 : Fintype ι], ¬LinearIndependent R v ↔ ∃ g, ∑ i, g i • v i = 0 ∧ ∃ i, g i ≠ 0 := by
  exact?

-- TIER1-AESOP
example : ∀ {ι : Type u'} {R : Type u_2} {M : Type u_4} [inst : Ring R] [inst_1 : AddCommMonoid M] [inst_2 : _root_.Module R M]
  {v : ι → M} [inst_3 : Fintype ι], ¬LinearIndependent R v ↔ ∃ g, ∑ i, g i • v i = 0 ∧ ∃ i, g i ≠ 0 := by
  aesop

-- TIER2 ZMod 2
example : {R : Type u_2} {M : Type u_4} [inst : Ring R] [inst_1 : AddCommMonoid M] [inst_2 : _root_.Module R M]
  {v : ZMod 2 → M} [inst_3 : Fintype ZMod 2], ¬LinearIndependent R v ↔ ∃ g, ∑ i, g i • v i = 0 ∧ ∃ i, g i ≠ 0 := by decide

-- TIER2 ZMod 3
example : {R : Type u_2} {M : Type u_4} [inst : Ring R] [inst_1 : AddCommMonoid M] [inst_2 : _root_.Module R M]
  {v : ZMod 3 → M} [inst_3 : Fintype ZMod 3], ¬LinearIndependent R v ↔ ∃ g, ∑ i, g i • v i = 0 ∧ ∃ i, g i ≠ 0 := by decide

-- TIER2 ZMod 4
example : {R : Type u_2} {M : Type u_4} [inst : Ring R] [inst_1 : AddCommMonoid M] [inst_2 : _root_.Module R M]
  {v : ZMod 4 → M} [inst_3 : Fintype ZMod 4], ¬LinearIndependent R v ↔ ∃ g, ∑ i, g i • v i = 0 ∧ ∃ i, g i ≠ 0 := by decide

-- TIER2 ZMod 6
example : {R : Type u_2} {M : Type u_4} [inst : Ring R] [inst_1 : AddCommMonoid M] [inst_2 : _root_.Module R M]
  {v : ZMod 6 → M} [inst_3 : Fintype ZMod 6], ¬LinearIndependent R v ↔ ∃ g, ∑ i, g i • v i = 0 ∧ ∃ i, g i ≠ 0 := by decide

-- TIER2 ZMod 8
example : {R : Type u_2} {M : Type u_4} [inst : Ring R] [inst_1 : AddCommMonoid M] [inst_2 : _root_.Module R M]
  {v : ZMod 8 → M} [inst_3 : Fintype ZMod 8], ¬LinearIndependent R v ↔ ∃ g, ∑ i, g i • v i = 0 ∧ ∃ i, g i ≠ 0 := by decide
