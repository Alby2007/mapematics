import Mathlib
set_option maxErrors 1000000
open Polynomial
open scoped Quaternion

-- TAG: TIER1-EXACT
example : ∀ {G : Type u_1} [inst : DivisionMonoid G] [inst_1 : Fintype G] {x : G}, orderOf x ∣ Fintype.card G := by
  exact?

-- TAG: TIER1-AESOP
example : ∀ {G : Type u_1} [inst : DivisionMonoid G] [inst_1 : Fintype G] {x : G}, orderOf x ∣ Fintype.card G := by
  aesop

-- TAG: TIER2-zmod2-c0|decide
example : ∃ {x : (ZMod 2)}, ¬ (orderOf x ∣ Fintype.card (ZMod 2)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(0 : ZMod 2), ?_⟩
  decide

-- TAG: TIER2-zmod2-c0|native_decide
example : ∃ {x : (ZMod 2)}, ¬ (orderOf x ∣ Fintype.card (ZMod 2)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(0 : ZMod 2), ?_⟩
  native_decide

-- TAG: TIER2-zmod2-c0|norm_num
example : ∃ {x : (ZMod 2)}, ¬ (orderOf x ∣ Fintype.card (ZMod 2)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(0 : ZMod 2), ?_⟩
  norm_num

-- TAG: TIER2-zmod2-c0|simp
example : ∃ {x : (ZMod 2)}, ¬ (orderOf x ∣ Fintype.card (ZMod 2)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(0 : ZMod 2), ?_⟩
  simp

-- TAG: TIER2-zmod2-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {x : (ZMod 2)}, ¬ (orderOf x ∣ Fintype.card (ZMod 2)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(0 : ZMod 2), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod2-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ {x : (ZMod 2)}, ¬ (orderOf x ∣ Fintype.card (ZMod 2)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(0 : ZMod 2), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod2-c0|rw [orderOf_zero]; norm_num
example : ∃ {x : (ZMod 2)}, ¬ (orderOf x ∣ Fintype.card (ZMod 2)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(0 : ZMod 2), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod2-c0|tauto
example : ∃ {x : (ZMod 2)}, ¬ (orderOf x ∣ Fintype.card (ZMod 2)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(0 : ZMod 2), ?_⟩
  tauto

-- TAG: TIER2-zmod2-c1|decide
example : ∃ {x : (ZMod 2)}, ¬ (orderOf x ∣ Fintype.card (ZMod 2)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(1 : ZMod 2), ?_⟩
  decide

-- TAG: TIER2-zmod2-c1|native_decide
example : ∃ {x : (ZMod 2)}, ¬ (orderOf x ∣ Fintype.card (ZMod 2)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(1 : ZMod 2), ?_⟩
  native_decide

-- TAG: TIER2-zmod2-c1|norm_num
example : ∃ {x : (ZMod 2)}, ¬ (orderOf x ∣ Fintype.card (ZMod 2)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(1 : ZMod 2), ?_⟩
  norm_num

-- TAG: TIER2-zmod2-c1|simp
example : ∃ {x : (ZMod 2)}, ¬ (orderOf x ∣ Fintype.card (ZMod 2)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(1 : ZMod 2), ?_⟩
  simp

-- TAG: TIER2-zmod2-c1|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {x : (ZMod 2)}, ¬ (orderOf x ∣ Fintype.card (ZMod 2)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(1 : ZMod 2), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod2-c1|rw [Ideal.isPrime_iff]; tauto
example : ∃ {x : (ZMod 2)}, ¬ (orderOf x ∣ Fintype.card (ZMod 2)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(1 : ZMod 2), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod2-c1|rw [orderOf_zero]; norm_num
example : ∃ {x : (ZMod 2)}, ¬ (orderOf x ∣ Fintype.card (ZMod 2)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(1 : ZMod 2), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod2-c1|tauto
example : ∃ {x : (ZMod 2)}, ¬ (orderOf x ∣ Fintype.card (ZMod 2)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(1 : ZMod 2), ?_⟩
  tauto

-- TAG: TIER2-zmod3-c0|decide
example : ∃ {x : (ZMod 3)}, ¬ (orderOf x ∣ Fintype.card (ZMod 3)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(0 : ZMod 3), ?_⟩
  decide

-- TAG: TIER2-zmod3-c0|native_decide
example : ∃ {x : (ZMod 3)}, ¬ (orderOf x ∣ Fintype.card (ZMod 3)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(0 : ZMod 3), ?_⟩
  native_decide

-- TAG: TIER2-zmod3-c0|norm_num
example : ∃ {x : (ZMod 3)}, ¬ (orderOf x ∣ Fintype.card (ZMod 3)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(0 : ZMod 3), ?_⟩
  norm_num

-- TAG: TIER2-zmod3-c0|simp
example : ∃ {x : (ZMod 3)}, ¬ (orderOf x ∣ Fintype.card (ZMod 3)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(0 : ZMod 3), ?_⟩
  simp

-- TAG: TIER2-zmod3-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {x : (ZMod 3)}, ¬ (orderOf x ∣ Fintype.card (ZMod 3)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(0 : ZMod 3), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod3-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ {x : (ZMod 3)}, ¬ (orderOf x ∣ Fintype.card (ZMod 3)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(0 : ZMod 3), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod3-c0|rw [orderOf_zero]; norm_num
example : ∃ {x : (ZMod 3)}, ¬ (orderOf x ∣ Fintype.card (ZMod 3)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(0 : ZMod 3), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod3-c0|tauto
example : ∃ {x : (ZMod 3)}, ¬ (orderOf x ∣ Fintype.card (ZMod 3)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(0 : ZMod 3), ?_⟩
  tauto

-- TAG: TIER2-zmod3-c1|decide
example : ∃ {x : (ZMod 3)}, ¬ (orderOf x ∣ Fintype.card (ZMod 3)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(2 : ZMod 3), ?_⟩
  decide

-- TAG: TIER2-zmod3-c1|native_decide
example : ∃ {x : (ZMod 3)}, ¬ (orderOf x ∣ Fintype.card (ZMod 3)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(2 : ZMod 3), ?_⟩
  native_decide

-- TAG: TIER2-zmod3-c1|norm_num
example : ∃ {x : (ZMod 3)}, ¬ (orderOf x ∣ Fintype.card (ZMod 3)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(2 : ZMod 3), ?_⟩
  norm_num

-- TAG: TIER2-zmod3-c1|simp
example : ∃ {x : (ZMod 3)}, ¬ (orderOf x ∣ Fintype.card (ZMod 3)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(2 : ZMod 3), ?_⟩
  simp

-- TAG: TIER2-zmod3-c1|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {x : (ZMod 3)}, ¬ (orderOf x ∣ Fintype.card (ZMod 3)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(2 : ZMod 3), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod3-c1|rw [Ideal.isPrime_iff]; tauto
example : ∃ {x : (ZMod 3)}, ¬ (orderOf x ∣ Fintype.card (ZMod 3)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(2 : ZMod 3), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod3-c1|rw [orderOf_zero]; norm_num
example : ∃ {x : (ZMod 3)}, ¬ (orderOf x ∣ Fintype.card (ZMod 3)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(2 : ZMod 3), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod3-c1|tauto
example : ∃ {x : (ZMod 3)}, ¬ (orderOf x ∣ Fintype.card (ZMod 3)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(2 : ZMod 3), ?_⟩
  tauto

-- TAG: TIER2-zmod4-c0|decide
example : ∃ {x : (ZMod 4)}, ¬ (orderOf x ∣ Fintype.card (ZMod 4)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(0 : ZMod 4), ?_⟩
  decide

-- TAG: TIER2-zmod4-c0|native_decide
example : ∃ {x : (ZMod 4)}, ¬ (orderOf x ∣ Fintype.card (ZMod 4)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(0 : ZMod 4), ?_⟩
  native_decide

-- TAG: TIER2-zmod4-c0|norm_num
example : ∃ {x : (ZMod 4)}, ¬ (orderOf x ∣ Fintype.card (ZMod 4)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(0 : ZMod 4), ?_⟩
  norm_num

-- TAG: TIER2-zmod4-c0|simp
example : ∃ {x : (ZMod 4)}, ¬ (orderOf x ∣ Fintype.card (ZMod 4)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(0 : ZMod 4), ?_⟩
  simp

-- TAG: TIER2-zmod4-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {x : (ZMod 4)}, ¬ (orderOf x ∣ Fintype.card (ZMod 4)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(0 : ZMod 4), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod4-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ {x : (ZMod 4)}, ¬ (orderOf x ∣ Fintype.card (ZMod 4)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(0 : ZMod 4), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod4-c0|rw [orderOf_zero]; norm_num
example : ∃ {x : (ZMod 4)}, ¬ (orderOf x ∣ Fintype.card (ZMod 4)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(0 : ZMod 4), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod4-c0|tauto
example : ∃ {x : (ZMod 4)}, ¬ (orderOf x ∣ Fintype.card (ZMod 4)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(0 : ZMod 4), ?_⟩
  tauto

-- TAG: TIER2-zmod4-c1|decide
example : ∃ {x : (ZMod 4)}, ¬ (orderOf x ∣ Fintype.card (ZMod 4)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(2 : ZMod 4), ?_⟩
  decide

-- TAG: TIER2-zmod4-c1|native_decide
example : ∃ {x : (ZMod 4)}, ¬ (orderOf x ∣ Fintype.card (ZMod 4)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(2 : ZMod 4), ?_⟩
  native_decide

-- TAG: TIER2-zmod4-c1|norm_num
example : ∃ {x : (ZMod 4)}, ¬ (orderOf x ∣ Fintype.card (ZMod 4)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(2 : ZMod 4), ?_⟩
  norm_num

-- TAG: TIER2-zmod4-c1|simp
example : ∃ {x : (ZMod 4)}, ¬ (orderOf x ∣ Fintype.card (ZMod 4)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(2 : ZMod 4), ?_⟩
  simp

-- TAG: TIER2-zmod4-c1|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {x : (ZMod 4)}, ¬ (orderOf x ∣ Fintype.card (ZMod 4)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(2 : ZMod 4), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod4-c1|rw [Ideal.isPrime_iff]; tauto
example : ∃ {x : (ZMod 4)}, ¬ (orderOf x ∣ Fintype.card (ZMod 4)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(2 : ZMod 4), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod4-c1|rw [orderOf_zero]; norm_num
example : ∃ {x : (ZMod 4)}, ¬ (orderOf x ∣ Fintype.card (ZMod 4)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(2 : ZMod 4), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod4-c1|tauto
example : ∃ {x : (ZMod 4)}, ¬ (orderOf x ∣ Fintype.card (ZMod 4)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(2 : ZMod 4), ?_⟩
  tauto

-- TAG: TIER2-zmod6-c0|decide
example : ∃ {x : (ZMod 6)}, ¬ (orderOf x ∣ Fintype.card (ZMod 6)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(0 : ZMod 6), ?_⟩
  decide

-- TAG: TIER2-zmod6-c0|native_decide
example : ∃ {x : (ZMod 6)}, ¬ (orderOf x ∣ Fintype.card (ZMod 6)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(0 : ZMod 6), ?_⟩
  native_decide

-- TAG: TIER2-zmod6-c0|norm_num
example : ∃ {x : (ZMod 6)}, ¬ (orderOf x ∣ Fintype.card (ZMod 6)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(0 : ZMod 6), ?_⟩
  norm_num

-- TAG: TIER2-zmod6-c0|simp
example : ∃ {x : (ZMod 6)}, ¬ (orderOf x ∣ Fintype.card (ZMod 6)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(0 : ZMod 6), ?_⟩
  simp

-- TAG: TIER2-zmod6-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {x : (ZMod 6)}, ¬ (orderOf x ∣ Fintype.card (ZMod 6)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(0 : ZMod 6), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod6-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ {x : (ZMod 6)}, ¬ (orderOf x ∣ Fintype.card (ZMod 6)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(0 : ZMod 6), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod6-c0|rw [orderOf_zero]; norm_num
example : ∃ {x : (ZMod 6)}, ¬ (orderOf x ∣ Fintype.card (ZMod 6)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(0 : ZMod 6), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod6-c0|tauto
example : ∃ {x : (ZMod 6)}, ¬ (orderOf x ∣ Fintype.card (ZMod 6)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(0 : ZMod 6), ?_⟩
  tauto

-- TAG: TIER2-zmod6-c1|decide
example : ∃ {x : (ZMod 6)}, ¬ (orderOf x ∣ Fintype.card (ZMod 6)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(2 : ZMod 6), ?_⟩
  decide

-- TAG: TIER2-zmod6-c1|native_decide
example : ∃ {x : (ZMod 6)}, ¬ (orderOf x ∣ Fintype.card (ZMod 6)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(2 : ZMod 6), ?_⟩
  native_decide

-- TAG: TIER2-zmod6-c1|norm_num
example : ∃ {x : (ZMod 6)}, ¬ (orderOf x ∣ Fintype.card (ZMod 6)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(2 : ZMod 6), ?_⟩
  norm_num

-- TAG: TIER2-zmod6-c1|simp
example : ∃ {x : (ZMod 6)}, ¬ (orderOf x ∣ Fintype.card (ZMod 6)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(2 : ZMod 6), ?_⟩
  simp

-- TAG: TIER2-zmod6-c1|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {x : (ZMod 6)}, ¬ (orderOf x ∣ Fintype.card (ZMod 6)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(2 : ZMod 6), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod6-c1|rw [Ideal.isPrime_iff]; tauto
example : ∃ {x : (ZMod 6)}, ¬ (orderOf x ∣ Fintype.card (ZMod 6)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(2 : ZMod 6), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod6-c1|rw [orderOf_zero]; norm_num
example : ∃ {x : (ZMod 6)}, ¬ (orderOf x ∣ Fintype.card (ZMod 6)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(2 : ZMod 6), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod6-c1|tauto
example : ∃ {x : (ZMod 6)}, ¬ (orderOf x ∣ Fintype.card (ZMod 6)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(2 : ZMod 6), ?_⟩
  tauto

-- TAG: TIER2-zmod8-c0|decide
example : ∃ {x : (ZMod 8)}, ¬ (orderOf x ∣ Fintype.card (ZMod 8)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(0 : ZMod 8), ?_⟩
  decide

-- TAG: TIER2-zmod8-c0|native_decide
example : ∃ {x : (ZMod 8)}, ¬ (orderOf x ∣ Fintype.card (ZMod 8)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(0 : ZMod 8), ?_⟩
  native_decide

-- TAG: TIER2-zmod8-c0|norm_num
example : ∃ {x : (ZMod 8)}, ¬ (orderOf x ∣ Fintype.card (ZMod 8)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(0 : ZMod 8), ?_⟩
  norm_num

-- TAG: TIER2-zmod8-c0|simp
example : ∃ {x : (ZMod 8)}, ¬ (orderOf x ∣ Fintype.card (ZMod 8)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(0 : ZMod 8), ?_⟩
  simp

-- TAG: TIER2-zmod8-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {x : (ZMod 8)}, ¬ (orderOf x ∣ Fintype.card (ZMod 8)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(0 : ZMod 8), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod8-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ {x : (ZMod 8)}, ¬ (orderOf x ∣ Fintype.card (ZMod 8)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(0 : ZMod 8), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod8-c0|rw [orderOf_zero]; norm_num
example : ∃ {x : (ZMod 8)}, ¬ (orderOf x ∣ Fintype.card (ZMod 8)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(0 : ZMod 8), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod8-c0|tauto
example : ∃ {x : (ZMod 8)}, ¬ (orderOf x ∣ Fintype.card (ZMod 8)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(0 : ZMod 8), ?_⟩
  tauto

-- TAG: TIER2-zmod8-c1|decide
example : ∃ {x : (ZMod 8)}, ¬ (orderOf x ∣ Fintype.card (ZMod 8)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(2 : ZMod 8), ?_⟩
  decide

-- TAG: TIER2-zmod8-c1|native_decide
example : ∃ {x : (ZMod 8)}, ¬ (orderOf x ∣ Fintype.card (ZMod 8)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(2 : ZMod 8), ?_⟩
  native_decide

-- TAG: TIER2-zmod8-c1|norm_num
example : ∃ {x : (ZMod 8)}, ¬ (orderOf x ∣ Fintype.card (ZMod 8)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(2 : ZMod 8), ?_⟩
  norm_num

-- TAG: TIER2-zmod8-c1|simp
example : ∃ {x : (ZMod 8)}, ¬ (orderOf x ∣ Fintype.card (ZMod 8)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(2 : ZMod 8), ?_⟩
  simp

-- TAG: TIER2-zmod8-c1|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {x : (ZMod 8)}, ¬ (orderOf x ∣ Fintype.card (ZMod 8)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(2 : ZMod 8), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod8-c1|rw [Ideal.isPrime_iff]; tauto
example : ∃ {x : (ZMod 8)}, ¬ (orderOf x ∣ Fintype.card (ZMod 8)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(2 : ZMod 8), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod8-c1|rw [orderOf_zero]; norm_num
example : ∃ {x : (ZMod 8)}, ¬ (orderOf x ∣ Fintype.card (ZMod 8)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(2 : ZMod 8), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod8-c1|tauto
example : ∃ {x : (ZMod 8)}, ¬ (orderOf x ∣ Fintype.card (ZMod 8)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(2 : ZMod 8), ?_⟩
  tauto

-- TAG: TIER2-zmod2xzmod2-c0|decide
example : ∃ {x : (ZMod 2 × ZMod 2)}, ¬ (orderOf x ∣ Fintype.card (ZMod 2 × ZMod 2)) := by
  refine ⟨(0, 0), ?_⟩
  decide

-- TAG: TIER2-zmod2xzmod2-c0|native_decide
example : ∃ {x : (ZMod 2 × ZMod 2)}, ¬ (orderOf x ∣ Fintype.card (ZMod 2 × ZMod 2)) := by
  refine ⟨(0, 0), ?_⟩
  native_decide

-- TAG: TIER2-zmod2xzmod2-c0|norm_num
example : ∃ {x : (ZMod 2 × ZMod 2)}, ¬ (orderOf x ∣ Fintype.card (ZMod 2 × ZMod 2)) := by
  refine ⟨(0, 0), ?_⟩
  norm_num

-- TAG: TIER2-zmod2xzmod2-c0|simp
example : ∃ {x : (ZMod 2 × ZMod 2)}, ¬ (orderOf x ∣ Fintype.card (ZMod 2 × ZMod 2)) := by
  refine ⟨(0, 0), ?_⟩
  simp

-- TAG: TIER2-zmod2xzmod2-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {x : (ZMod 2 × ZMod 2)}, ¬ (orderOf x ∣ Fintype.card (ZMod 2 × ZMod 2)) := by
  refine ⟨(0, 0), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod2xzmod2-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ {x : (ZMod 2 × ZMod 2)}, ¬ (orderOf x ∣ Fintype.card (ZMod 2 × ZMod 2)) := by
  refine ⟨(0, 0), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod2xzmod2-c0|rw [orderOf_zero]; norm_num
example : ∃ {x : (ZMod 2 × ZMod 2)}, ¬ (orderOf x ∣ Fintype.card (ZMod 2 × ZMod 2)) := by
  refine ⟨(0, 0), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod2xzmod2-c0|tauto
example : ∃ {x : (ZMod 2 × ZMod 2)}, ¬ (orderOf x ∣ Fintype.card (ZMod 2 × ZMod 2)) := by
  refine ⟨(0, 0), ?_⟩
  tauto

-- TAG: TIER2-zmod2xzmod2-c1|decide
example : ∃ {x : (ZMod 2 × ZMod 2)}, ¬ (orderOf x ∣ Fintype.card (ZMod 2 × ZMod 2)) := by
  refine ⟨(1, 0), ?_⟩
  decide

-- TAG: TIER2-zmod2xzmod2-c1|native_decide
example : ∃ {x : (ZMod 2 × ZMod 2)}, ¬ (orderOf x ∣ Fintype.card (ZMod 2 × ZMod 2)) := by
  refine ⟨(1, 0), ?_⟩
  native_decide

-- TAG: TIER2-zmod2xzmod2-c1|norm_num
example : ∃ {x : (ZMod 2 × ZMod 2)}, ¬ (orderOf x ∣ Fintype.card (ZMod 2 × ZMod 2)) := by
  refine ⟨(1, 0), ?_⟩
  norm_num

-- TAG: TIER2-zmod2xzmod2-c1|simp
example : ∃ {x : (ZMod 2 × ZMod 2)}, ¬ (orderOf x ∣ Fintype.card (ZMod 2 × ZMod 2)) := by
  refine ⟨(1, 0), ?_⟩
  simp

-- TAG: TIER2-zmod2xzmod2-c1|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {x : (ZMod 2 × ZMod 2)}, ¬ (orderOf x ∣ Fintype.card (ZMod 2 × ZMod 2)) := by
  refine ⟨(1, 0), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod2xzmod2-c1|rw [Ideal.isPrime_iff]; tauto
example : ∃ {x : (ZMod 2 × ZMod 2)}, ¬ (orderOf x ∣ Fintype.card (ZMod 2 × ZMod 2)) := by
  refine ⟨(1, 0), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod2xzmod2-c1|rw [orderOf_zero]; norm_num
example : ∃ {x : (ZMod 2 × ZMod 2)}, ¬ (orderOf x ∣ Fintype.card (ZMod 2 × ZMod 2)) := by
  refine ⟨(1, 0), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod2xzmod2-c1|tauto
example : ∃ {x : (ZMod 2 × ZMod 2)}, ¬ (orderOf x ∣ Fintype.card (ZMod 2 × ZMod 2)) := by
  refine ⟨(1, 0), ?_⟩
  tauto

-- TAG: TIER2-multnat-c0|decide
example : ∃ {x : (Multiplicative ℕ)}, ¬ (orderOf x ∣ Fintype.card (Multiplicative ℕ)) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  decide

-- TAG: TIER2-multnat-c0|native_decide
example : ∃ {x : (Multiplicative ℕ)}, ¬ (orderOf x ∣ Fintype.card (Multiplicative ℕ)) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  native_decide

-- TAG: TIER2-multnat-c0|norm_num
example : ∃ {x : (Multiplicative ℕ)}, ¬ (orderOf x ∣ Fintype.card (Multiplicative ℕ)) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  norm_num

-- TAG: TIER2-multnat-c0|simp
example : ∃ {x : (Multiplicative ℕ)}, ¬ (orderOf x ∣ Fintype.card (Multiplicative ℕ)) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  simp

-- TAG: TIER2-multnat-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {x : (Multiplicative ℕ)}, ¬ (orderOf x ∣ Fintype.card (Multiplicative ℕ)) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-multnat-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ {x : (Multiplicative ℕ)}, ¬ (orderOf x ∣ Fintype.card (Multiplicative ℕ)) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-multnat-c0|rw [orderOf_zero]; norm_num
example : ∃ {x : (Multiplicative ℕ)}, ¬ (orderOf x ∣ Fintype.card (Multiplicative ℕ)) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-multnat-c0|tauto
example : ∃ {x : (Multiplicative ℕ)}, ¬ (orderOf x ∣ Fintype.card (Multiplicative ℕ)) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  tauto

-- TAG: TIER2-multint-c0|decide
example : ∃ {x : (Multiplicative ℤ)}, ¬ (orderOf x ∣ Fintype.card (Multiplicative ℤ)) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  decide

-- TAG: TIER2-multint-c0|native_decide
example : ∃ {x : (Multiplicative ℤ)}, ¬ (orderOf x ∣ Fintype.card (Multiplicative ℤ)) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  native_decide

-- TAG: TIER2-multint-c0|norm_num
example : ∃ {x : (Multiplicative ℤ)}, ¬ (orderOf x ∣ Fintype.card (Multiplicative ℤ)) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  norm_num

-- TAG: TIER2-multint-c0|simp
example : ∃ {x : (Multiplicative ℤ)}, ¬ (orderOf x ∣ Fintype.card (Multiplicative ℤ)) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  simp

-- TAG: TIER2-multint-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {x : (Multiplicative ℤ)}, ¬ (orderOf x ∣ Fintype.card (Multiplicative ℤ)) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-multint-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ {x : (Multiplicative ℤ)}, ¬ (orderOf x ∣ Fintype.card (Multiplicative ℤ)) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-multint-c0|rw [orderOf_zero]; norm_num
example : ∃ {x : (Multiplicative ℤ)}, ¬ (orderOf x ∣ Fintype.card (Multiplicative ℤ)) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-multint-c0|tauto
example : ∃ {x : (Multiplicative ℤ)}, ¬ (orderOf x ∣ Fintype.card (Multiplicative ℤ)) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  tauto

-- TAG: TIER2-matzmod2-c0|decide
example : ∃ {x : (Matrix (Fin 2) (Fin 2) (ZMod 2))}, ¬ (orderOf x ∣ Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
  refine ⟨(0 : Matrix (Fin 2) (Fin 2) (ZMod 2)), ?_⟩
  decide

-- TAG: TIER2-matzmod2-c0|native_decide
example : ∃ {x : (Matrix (Fin 2) (Fin 2) (ZMod 2))}, ¬ (orderOf x ∣ Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
  refine ⟨(0 : Matrix (Fin 2) (Fin 2) (ZMod 2)), ?_⟩
  native_decide

-- TAG: TIER2-matzmod2-c0|norm_num
example : ∃ {x : (Matrix (Fin 2) (Fin 2) (ZMod 2))}, ¬ (orderOf x ∣ Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
  refine ⟨(0 : Matrix (Fin 2) (Fin 2) (ZMod 2)), ?_⟩
  norm_num

-- TAG: TIER2-matzmod2-c0|simp
example : ∃ {x : (Matrix (Fin 2) (Fin 2) (ZMod 2))}, ¬ (orderOf x ∣ Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
  refine ⟨(0 : Matrix (Fin 2) (Fin 2) (ZMod 2)), ?_⟩
  simp

-- TAG: TIER2-matzmod2-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {x : (Matrix (Fin 2) (Fin 2) (ZMod 2))}, ¬ (orderOf x ∣ Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
  refine ⟨(0 : Matrix (Fin 2) (Fin 2) (ZMod 2)), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-matzmod2-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ {x : (Matrix (Fin 2) (Fin 2) (ZMod 2))}, ¬ (orderOf x ∣ Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
  refine ⟨(0 : Matrix (Fin 2) (Fin 2) (ZMod 2)), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-matzmod2-c0|rw [orderOf_zero]; norm_num
example : ∃ {x : (Matrix (Fin 2) (Fin 2) (ZMod 2))}, ¬ (orderOf x ∣ Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
  refine ⟨(0 : Matrix (Fin 2) (Fin 2) (ZMod 2)), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-matzmod2-c0|tauto
example : ∃ {x : (Matrix (Fin 2) (Fin 2) (ZMod 2))}, ¬ (orderOf x ∣ Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
  refine ⟨(0 : Matrix (Fin 2) (Fin 2) (ZMod 2)), ?_⟩
  tauto

-- TAG: TIER2-quaternion-c0|decide
example : ∃ {x : (Quaternion ℚ)}, ¬ (orderOf x ∣ Fintype.card (Quaternion ℚ)) := by
  refine ⟨(⟨0, 1, 0, 0⟩ : Quaternion ℚ), ?_⟩
  decide

-- TAG: TIER2-quaternion-c0|native_decide
example : ∃ {x : (Quaternion ℚ)}, ¬ (orderOf x ∣ Fintype.card (Quaternion ℚ)) := by
  refine ⟨(⟨0, 1, 0, 0⟩ : Quaternion ℚ), ?_⟩
  native_decide

-- TAG: TIER2-quaternion-c0|norm_num
example : ∃ {x : (Quaternion ℚ)}, ¬ (orderOf x ∣ Fintype.card (Quaternion ℚ)) := by
  refine ⟨(⟨0, 1, 0, 0⟩ : Quaternion ℚ), ?_⟩
  norm_num

-- TAG: TIER2-quaternion-c0|simp
example : ∃ {x : (Quaternion ℚ)}, ¬ (orderOf x ∣ Fintype.card (Quaternion ℚ)) := by
  refine ⟨(⟨0, 1, 0, 0⟩ : Quaternion ℚ), ?_⟩
  simp

-- TAG: TIER2-quaternion-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {x : (Quaternion ℚ)}, ¬ (orderOf x ∣ Fintype.card (Quaternion ℚ)) := by
  refine ⟨(⟨0, 1, 0, 0⟩ : Quaternion ℚ), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-quaternion-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ {x : (Quaternion ℚ)}, ¬ (orderOf x ∣ Fintype.card (Quaternion ℚ)) := by
  refine ⟨(⟨0, 1, 0, 0⟩ : Quaternion ℚ), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-quaternion-c0|rw [orderOf_zero]; norm_num
example : ∃ {x : (Quaternion ℚ)}, ¬ (orderOf x ∣ Fintype.card (Quaternion ℚ)) := by
  refine ⟨(⟨0, 1, 0, 0⟩ : Quaternion ℚ), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-quaternion-c0|tauto
example : ∃ {x : (Quaternion ℚ)}, ¬ (orderOf x ∣ Fintype.card (Quaternion ℚ)) := by
  refine ⟨(⟨0, 1, 0, 0⟩ : Quaternion ℚ), ?_⟩
  tauto

-- TAG: TIER2-quaternion-c1|decide
example : ∃ {x : (Quaternion ℚ)}, ¬ (orderOf x ∣ Fintype.card (Quaternion ℚ)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  decide

-- TAG: TIER2-quaternion-c1|native_decide
example : ∃ {x : (Quaternion ℚ)}, ¬ (orderOf x ∣ Fintype.card (Quaternion ℚ)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  native_decide

-- TAG: TIER2-quaternion-c1|norm_num
example : ∃ {x : (Quaternion ℚ)}, ¬ (orderOf x ∣ Fintype.card (Quaternion ℚ)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  norm_num

-- TAG: TIER2-quaternion-c1|simp
example : ∃ {x : (Quaternion ℚ)}, ¬ (orderOf x ∣ Fintype.card (Quaternion ℚ)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  simp

-- TAG: TIER2-quaternion-c1|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {x : (Quaternion ℚ)}, ¬ (orderOf x ∣ Fintype.card (Quaternion ℚ)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-quaternion-c1|rw [Ideal.isPrime_iff]; tauto
example : ∃ {x : (Quaternion ℚ)}, ¬ (orderOf x ∣ Fintype.card (Quaternion ℚ)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-quaternion-c1|rw [orderOf_zero]; norm_num
example : ∃ {x : (Quaternion ℚ)}, ¬ (orderOf x ∣ Fintype.card (Quaternion ℚ)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-quaternion-c1|tauto
example : ∃ {x : (Quaternion ℚ)}, ¬ (orderOf x ∣ Fintype.card (Quaternion ℚ)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  tauto

-- TAG: TIER2-quaternion-c2|decide
example : ∃ {x : (Quaternion ℚ)}, ¬ (orderOf x ∣ Fintype.card (Quaternion ℚ)) := by
  refine ⟨(⟨1, 1, 0, 0⟩ : Quaternion ℚ), ?_⟩
  decide

-- TAG: TIER2-quaternion-c2|native_decide
example : ∃ {x : (Quaternion ℚ)}, ¬ (orderOf x ∣ Fintype.card (Quaternion ℚ)) := by
  refine ⟨(⟨1, 1, 0, 0⟩ : Quaternion ℚ), ?_⟩
  native_decide

-- TAG: TIER2-quaternion-c2|norm_num
example : ∃ {x : (Quaternion ℚ)}, ¬ (orderOf x ∣ Fintype.card (Quaternion ℚ)) := by
  refine ⟨(⟨1, 1, 0, 0⟩ : Quaternion ℚ), ?_⟩
  norm_num

-- TAG: TIER2-quaternion-c2|simp
example : ∃ {x : (Quaternion ℚ)}, ¬ (orderOf x ∣ Fintype.card (Quaternion ℚ)) := by
  refine ⟨(⟨1, 1, 0, 0⟩ : Quaternion ℚ), ?_⟩
  simp

-- TAG: TIER2-quaternion-c2|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {x : (Quaternion ℚ)}, ¬ (orderOf x ∣ Fintype.card (Quaternion ℚ)) := by
  refine ⟨(⟨1, 1, 0, 0⟩ : Quaternion ℚ), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-quaternion-c2|rw [Ideal.isPrime_iff]; tauto
example : ∃ {x : (Quaternion ℚ)}, ¬ (orderOf x ∣ Fintype.card (Quaternion ℚ)) := by
  refine ⟨(⟨1, 1, 0, 0⟩ : Quaternion ℚ), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-quaternion-c2|rw [orderOf_zero]; norm_num
example : ∃ {x : (Quaternion ℚ)}, ¬ (orderOf x ∣ Fintype.card (Quaternion ℚ)) := by
  refine ⟨(⟨1, 1, 0, 0⟩ : Quaternion ℚ), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-quaternion-c2|tauto
example : ∃ {x : (Quaternion ℚ)}, ¬ (orderOf x ∣ Fintype.card (Quaternion ℚ)) := by
  refine ⟨(⟨1, 1, 0, 0⟩ : Quaternion ℚ), ?_⟩
  tauto

-- TAG: TIER2-trivialring-c0|decide
example : ∃ {x : PUnit}, ¬ (orderOf x ∣ Fintype.card PUnit) := by
  refine ⟨PUnit.unit, ?_⟩
  decide

-- TAG: TIER2-trivialring-c0|native_decide
example : ∃ {x : PUnit}, ¬ (orderOf x ∣ Fintype.card PUnit) := by
  refine ⟨PUnit.unit, ?_⟩
  native_decide

-- TAG: TIER2-trivialring-c0|norm_num
example : ∃ {x : PUnit}, ¬ (orderOf x ∣ Fintype.card PUnit) := by
  refine ⟨PUnit.unit, ?_⟩
  norm_num

-- TAG: TIER2-trivialring-c0|simp
example : ∃ {x : PUnit}, ¬ (orderOf x ∣ Fintype.card PUnit) := by
  refine ⟨PUnit.unit, ?_⟩
  simp

-- TAG: TIER2-trivialring-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {x : PUnit}, ¬ (orderOf x ∣ Fintype.card PUnit) := by
  refine ⟨PUnit.unit, ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-trivialring-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ {x : PUnit}, ¬ (orderOf x ∣ Fintype.card PUnit) := by
  refine ⟨PUnit.unit, ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-trivialring-c0|rw [orderOf_zero]; norm_num
example : ∃ {x : PUnit}, ¬ (orderOf x ∣ Fintype.card PUnit) := by
  refine ⟨PUnit.unit, ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-trivialring-c0|tauto
example : ∃ {x : PUnit}, ¬ (orderOf x ∣ Fintype.card PUnit) := by
  refine ⟨PUnit.unit, ?_⟩
  tauto

-- TAG: TIER2-natinf-c0|decide
example : ∃ {x : (ℕ∞)}, ¬ (orderOf x ∣ Fintype.card (ℕ∞)) := by
  refine ⟨(1 : ℕ∞), ?_⟩
  decide

-- TAG: TIER2-natinf-c0|native_decide
example : ∃ {x : (ℕ∞)}, ¬ (orderOf x ∣ Fintype.card (ℕ∞)) := by
  refine ⟨(1 : ℕ∞), ?_⟩
  native_decide

-- TAG: TIER2-natinf-c0|norm_num
example : ∃ {x : (ℕ∞)}, ¬ (orderOf x ∣ Fintype.card (ℕ∞)) := by
  refine ⟨(1 : ℕ∞), ?_⟩
  norm_num

-- TAG: TIER2-natinf-c0|simp
example : ∃ {x : (ℕ∞)}, ¬ (orderOf x ∣ Fintype.card (ℕ∞)) := by
  refine ⟨(1 : ℕ∞), ?_⟩
  simp

-- TAG: TIER2-natinf-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {x : (ℕ∞)}, ¬ (orderOf x ∣ Fintype.card (ℕ∞)) := by
  refine ⟨(1 : ℕ∞), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-natinf-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ {x : (ℕ∞)}, ¬ (orderOf x ∣ Fintype.card (ℕ∞)) := by
  refine ⟨(1 : ℕ∞), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-natinf-c0|rw [orderOf_zero]; norm_num
example : ∃ {x : (ℕ∞)}, ¬ (orderOf x ∣ Fintype.card (ℕ∞)) := by
  refine ⟨(1 : ℕ∞), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-natinf-c0|tauto
example : ∃ {x : (ℕ∞)}, ¬ (orderOf x ∣ Fintype.card (ℕ∞)) := by
  refine ⟨(1 : ℕ∞), ?_⟩
  tauto

-- TAG: TIER2-natinf-c1|decide
example : ∃ {x : (ℕ∞)}, ¬ (orderOf x ∣ Fintype.card (ℕ∞)) := by
  refine ⟨(⊤ : ℕ∞), ?_⟩
  decide

-- TAG: TIER2-natinf-c1|native_decide
example : ∃ {x : (ℕ∞)}, ¬ (orderOf x ∣ Fintype.card (ℕ∞)) := by
  refine ⟨(⊤ : ℕ∞), ?_⟩
  native_decide

-- TAG: TIER2-natinf-c1|norm_num
example : ∃ {x : (ℕ∞)}, ¬ (orderOf x ∣ Fintype.card (ℕ∞)) := by
  refine ⟨(⊤ : ℕ∞), ?_⟩
  norm_num

-- TAG: TIER2-natinf-c1|simp
example : ∃ {x : (ℕ∞)}, ¬ (orderOf x ∣ Fintype.card (ℕ∞)) := by
  refine ⟨(⊤ : ℕ∞), ?_⟩
  simp

-- TAG: TIER2-natinf-c1|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {x : (ℕ∞)}, ¬ (orderOf x ∣ Fintype.card (ℕ∞)) := by
  refine ⟨(⊤ : ℕ∞), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-natinf-c1|rw [Ideal.isPrime_iff]; tauto
example : ∃ {x : (ℕ∞)}, ¬ (orderOf x ∣ Fintype.card (ℕ∞)) := by
  refine ⟨(⊤ : ℕ∞), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-natinf-c1|rw [orderOf_zero]; norm_num
example : ∃ {x : (ℕ∞)}, ¬ (orderOf x ∣ Fintype.card (ℕ∞)) := by
  refine ⟨(⊤ : ℕ∞), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-natinf-c1|tauto
example : ∃ {x : (ℕ∞)}, ¬ (orderOf x ∣ Fintype.card (ℕ∞)) := by
  refine ⟨(⊤ : ℕ∞), ?_⟩
  tauto
