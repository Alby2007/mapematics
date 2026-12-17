import Mathlib
open Polynomial
open scoped Quaternion

-- TAG: TIER1-EXACT
example : ∀ {A : Type u_1} {B : Type u_2} [inst : CommRing A] [inst_1 : Ring B] [inst_2 : Algebra A B] {x : B} [NoZeroDivisors A]
  [IsDomain B], IsIntegral A x → Irreducible (minpoly A x) := by
  exact?

-- TAG: TIER1-AESOP
example : ∀ {A : Type u_1} {B : Type u_2} [inst : CommRing A] [inst_1 : Ring B] [inst_2 : Algebra A B] {x : B} [NoZeroDivisors A]
  [IsDomain B], IsIntegral A x → Irreducible (minpoly A x) := by
  aesop

-- TAG: TIER2-zmod2-c0|decide
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 2) x → Irreducible (minpoly (ZMod 2) x)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(0 : ZMod 2), ?_⟩
  decide

-- TAG: TIER2-zmod2-c0|native_decide
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 2) x → Irreducible (minpoly (ZMod 2) x)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(0 : ZMod 2), ?_⟩
  native_decide

-- TAG: TIER2-zmod2-c0|norm_num
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 2) x → Irreducible (minpoly (ZMod 2) x)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(0 : ZMod 2), ?_⟩
  norm_num

-- TAG: TIER2-zmod2-c0|simp
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 2) x → Irreducible (minpoly (ZMod 2) x)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(0 : ZMod 2), ?_⟩
  simp

-- TAG: TIER2-zmod2-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 2) x → Irreducible (minpoly (ZMod 2) x)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(0 : ZMod 2), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod2-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 2) x → Irreducible (minpoly (ZMod 2) x)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(0 : ZMod 2), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod2-c0|rw [orderOf_zero]; norm_num
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 2) x → Irreducible (minpoly (ZMod 2) x)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(0 : ZMod 2), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod2-c0|tauto
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 2) x → Irreducible (minpoly (ZMod 2) x)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(0 : ZMod 2), ?_⟩
  tauto

-- TAG: TIER2-zmod2-c1|decide
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 2) x → Irreducible (minpoly (ZMod 2) x)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(1 : ZMod 2), ?_⟩
  decide

-- TAG: TIER2-zmod2-c1|native_decide
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 2) x → Irreducible (minpoly (ZMod 2) x)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(1 : ZMod 2), ?_⟩
  native_decide

-- TAG: TIER2-zmod2-c1|norm_num
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 2) x → Irreducible (minpoly (ZMod 2) x)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(1 : ZMod 2), ?_⟩
  norm_num

-- TAG: TIER2-zmod2-c1|simp
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 2) x → Irreducible (minpoly (ZMod 2) x)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(1 : ZMod 2), ?_⟩
  simp

-- TAG: TIER2-zmod2-c1|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 2) x → Irreducible (minpoly (ZMod 2) x)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(1 : ZMod 2), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod2-c1|rw [Ideal.isPrime_iff]; tauto
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 2) x → Irreducible (minpoly (ZMod 2) x)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(1 : ZMod 2), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod2-c1|rw [orderOf_zero]; norm_num
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 2) x → Irreducible (minpoly (ZMod 2) x)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(1 : ZMod 2), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod2-c1|tauto
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 2) x → Irreducible (minpoly (ZMod 2) x)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(1 : ZMod 2), ?_⟩
  tauto

-- TAG: TIER2-zmod3-c0|decide
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 3) x → Irreducible (minpoly (ZMod 3) x)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(0 : ZMod 3), ?_⟩
  decide

-- TAG: TIER2-zmod3-c0|native_decide
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 3) x → Irreducible (minpoly (ZMod 3) x)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(0 : ZMod 3), ?_⟩
  native_decide

-- TAG: TIER2-zmod3-c0|norm_num
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 3) x → Irreducible (minpoly (ZMod 3) x)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(0 : ZMod 3), ?_⟩
  norm_num

-- TAG: TIER2-zmod3-c0|simp
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 3) x → Irreducible (minpoly (ZMod 3) x)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(0 : ZMod 3), ?_⟩
  simp

-- TAG: TIER2-zmod3-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 3) x → Irreducible (minpoly (ZMod 3) x)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(0 : ZMod 3), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod3-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 3) x → Irreducible (minpoly (ZMod 3) x)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(0 : ZMod 3), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod3-c0|rw [orderOf_zero]; norm_num
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 3) x → Irreducible (minpoly (ZMod 3) x)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(0 : ZMod 3), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod3-c0|tauto
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 3) x → Irreducible (minpoly (ZMod 3) x)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(0 : ZMod 3), ?_⟩
  tauto

-- TAG: TIER2-zmod3-c1|decide
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 3) x → Irreducible (minpoly (ZMod 3) x)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(2 : ZMod 3), ?_⟩
  decide

-- TAG: TIER2-zmod3-c1|native_decide
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 3) x → Irreducible (minpoly (ZMod 3) x)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(2 : ZMod 3), ?_⟩
  native_decide

-- TAG: TIER2-zmod3-c1|norm_num
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 3) x → Irreducible (minpoly (ZMod 3) x)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(2 : ZMod 3), ?_⟩
  norm_num

-- TAG: TIER2-zmod3-c1|simp
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 3) x → Irreducible (minpoly (ZMod 3) x)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(2 : ZMod 3), ?_⟩
  simp

-- TAG: TIER2-zmod3-c1|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 3) x → Irreducible (minpoly (ZMod 3) x)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(2 : ZMod 3), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod3-c1|rw [Ideal.isPrime_iff]; tauto
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 3) x → Irreducible (minpoly (ZMod 3) x)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(2 : ZMod 3), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod3-c1|rw [orderOf_zero]; norm_num
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 3) x → Irreducible (minpoly (ZMod 3) x)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(2 : ZMod 3), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod3-c1|tauto
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 3) x → Irreducible (minpoly (ZMod 3) x)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(2 : ZMod 3), ?_⟩
  tauto

-- TAG: TIER2-zmod4-c0|decide
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 4) x → Irreducible (minpoly (ZMod 4) x)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(0 : ZMod 4), ?_⟩
  decide

-- TAG: TIER2-zmod4-c0|native_decide
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 4) x → Irreducible (minpoly (ZMod 4) x)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(0 : ZMod 4), ?_⟩
  native_decide

-- TAG: TIER2-zmod4-c0|norm_num
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 4) x → Irreducible (minpoly (ZMod 4) x)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(0 : ZMod 4), ?_⟩
  norm_num

-- TAG: TIER2-zmod4-c0|simp
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 4) x → Irreducible (minpoly (ZMod 4) x)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(0 : ZMod 4), ?_⟩
  simp

-- TAG: TIER2-zmod4-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 4) x → Irreducible (minpoly (ZMod 4) x)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(0 : ZMod 4), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod4-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 4) x → Irreducible (minpoly (ZMod 4) x)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(0 : ZMod 4), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod4-c0|rw [orderOf_zero]; norm_num
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 4) x → Irreducible (minpoly (ZMod 4) x)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(0 : ZMod 4), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod4-c0|tauto
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 4) x → Irreducible (minpoly (ZMod 4) x)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(0 : ZMod 4), ?_⟩
  tauto

-- TAG: TIER2-zmod4-c1|decide
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 4) x → Irreducible (minpoly (ZMod 4) x)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(2 : ZMod 4), ?_⟩
  decide

-- TAG: TIER2-zmod4-c1|native_decide
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 4) x → Irreducible (minpoly (ZMod 4) x)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(2 : ZMod 4), ?_⟩
  native_decide

-- TAG: TIER2-zmod4-c1|norm_num
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 4) x → Irreducible (minpoly (ZMod 4) x)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(2 : ZMod 4), ?_⟩
  norm_num

-- TAG: TIER2-zmod4-c1|simp
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 4) x → Irreducible (minpoly (ZMod 4) x)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(2 : ZMod 4), ?_⟩
  simp

-- TAG: TIER2-zmod4-c1|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 4) x → Irreducible (minpoly (ZMod 4) x)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(2 : ZMod 4), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod4-c1|rw [Ideal.isPrime_iff]; tauto
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 4) x → Irreducible (minpoly (ZMod 4) x)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(2 : ZMod 4), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod4-c1|rw [orderOf_zero]; norm_num
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 4) x → Irreducible (minpoly (ZMod 4) x)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(2 : ZMod 4), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod4-c1|tauto
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 4) x → Irreducible (minpoly (ZMod 4) x)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(2 : ZMod 4), ?_⟩
  tauto

-- TAG: TIER2-zmod6-c0|decide
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 6) x → Irreducible (minpoly (ZMod 6) x)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(0 : ZMod 6), ?_⟩
  decide

-- TAG: TIER2-zmod6-c0|native_decide
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 6) x → Irreducible (minpoly (ZMod 6) x)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(0 : ZMod 6), ?_⟩
  native_decide

-- TAG: TIER2-zmod6-c0|norm_num
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 6) x → Irreducible (minpoly (ZMod 6) x)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(0 : ZMod 6), ?_⟩
  norm_num

-- TAG: TIER2-zmod6-c0|simp
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 6) x → Irreducible (minpoly (ZMod 6) x)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(0 : ZMod 6), ?_⟩
  simp

-- TAG: TIER2-zmod6-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 6) x → Irreducible (minpoly (ZMod 6) x)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(0 : ZMod 6), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod6-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 6) x → Irreducible (minpoly (ZMod 6) x)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(0 : ZMod 6), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod6-c0|rw [orderOf_zero]; norm_num
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 6) x → Irreducible (minpoly (ZMod 6) x)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(0 : ZMod 6), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod6-c0|tauto
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 6) x → Irreducible (minpoly (ZMod 6) x)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(0 : ZMod 6), ?_⟩
  tauto

-- TAG: TIER2-zmod6-c1|decide
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 6) x → Irreducible (minpoly (ZMod 6) x)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(2 : ZMod 6), ?_⟩
  decide

-- TAG: TIER2-zmod6-c1|native_decide
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 6) x → Irreducible (minpoly (ZMod 6) x)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(2 : ZMod 6), ?_⟩
  native_decide

-- TAG: TIER2-zmod6-c1|norm_num
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 6) x → Irreducible (minpoly (ZMod 6) x)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(2 : ZMod 6), ?_⟩
  norm_num

-- TAG: TIER2-zmod6-c1|simp
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 6) x → Irreducible (minpoly (ZMod 6) x)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(2 : ZMod 6), ?_⟩
  simp

-- TAG: TIER2-zmod6-c1|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 6) x → Irreducible (minpoly (ZMod 6) x)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(2 : ZMod 6), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod6-c1|rw [Ideal.isPrime_iff]; tauto
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 6) x → Irreducible (minpoly (ZMod 6) x)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(2 : ZMod 6), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod6-c1|rw [orderOf_zero]; norm_num
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 6) x → Irreducible (minpoly (ZMod 6) x)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(2 : ZMod 6), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod6-c1|tauto
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 6) x → Irreducible (minpoly (ZMod 6) x)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(2 : ZMod 6), ?_⟩
  tauto

-- TAG: TIER2-zmod8-c0|decide
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 8) x → Irreducible (minpoly (ZMod 8) x)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(0 : ZMod 8), ?_⟩
  decide

-- TAG: TIER2-zmod8-c0|native_decide
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 8) x → Irreducible (minpoly (ZMod 8) x)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(0 : ZMod 8), ?_⟩
  native_decide

-- TAG: TIER2-zmod8-c0|norm_num
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 8) x → Irreducible (minpoly (ZMod 8) x)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(0 : ZMod 8), ?_⟩
  norm_num

-- TAG: TIER2-zmod8-c0|simp
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 8) x → Irreducible (minpoly (ZMod 8) x)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(0 : ZMod 8), ?_⟩
  simp

-- TAG: TIER2-zmod8-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 8) x → Irreducible (minpoly (ZMod 8) x)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(0 : ZMod 8), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod8-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 8) x → Irreducible (minpoly (ZMod 8) x)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(0 : ZMod 8), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod8-c0|rw [orderOf_zero]; norm_num
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 8) x → Irreducible (minpoly (ZMod 8) x)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(0 : ZMod 8), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod8-c0|tauto
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 8) x → Irreducible (minpoly (ZMod 8) x)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(0 : ZMod 8), ?_⟩
  tauto

-- TAG: TIER2-zmod8-c1|decide
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 8) x → Irreducible (minpoly (ZMod 8) x)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(2 : ZMod 8), ?_⟩
  decide

-- TAG: TIER2-zmod8-c1|native_decide
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 8) x → Irreducible (minpoly (ZMod 8) x)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(2 : ZMod 8), ?_⟩
  native_decide

-- TAG: TIER2-zmod8-c1|norm_num
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 8) x → Irreducible (minpoly (ZMod 8) x)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(2 : ZMod 8), ?_⟩
  norm_num

-- TAG: TIER2-zmod8-c1|simp
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 8) x → Irreducible (minpoly (ZMod 8) x)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(2 : ZMod 8), ?_⟩
  simp

-- TAG: TIER2-zmod8-c1|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 8) x → Irreducible (minpoly (ZMod 8) x)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(2 : ZMod 8), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod8-c1|rw [Ideal.isPrime_iff]; tauto
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 8) x → Irreducible (minpoly (ZMod 8) x)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(2 : ZMod 8), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod8-c1|rw [orderOf_zero]; norm_num
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 8) x → Irreducible (minpoly (ZMod 8) x)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(2 : ZMod 8), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod8-c1|tauto
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 8) x → Irreducible (minpoly (ZMod 8) x)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(2 : ZMod 8), ?_⟩
  tauto

-- TAG: TIER2-zmod2xzmod2-c0|decide
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 2 × ZMod 2) x → Irreducible (minpoly (ZMod 2 × ZMod 2) x)) := by
  refine ⟨(0, 0), ?_⟩
  decide

-- TAG: TIER2-zmod2xzmod2-c0|native_decide
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 2 × ZMod 2) x → Irreducible (minpoly (ZMod 2 × ZMod 2) x)) := by
  refine ⟨(0, 0), ?_⟩
  native_decide

-- TAG: TIER2-zmod2xzmod2-c0|norm_num
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 2 × ZMod 2) x → Irreducible (minpoly (ZMod 2 × ZMod 2) x)) := by
  refine ⟨(0, 0), ?_⟩
  norm_num

-- TAG: TIER2-zmod2xzmod2-c0|simp
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 2 × ZMod 2) x → Irreducible (minpoly (ZMod 2 × ZMod 2) x)) := by
  refine ⟨(0, 0), ?_⟩
  simp

-- TAG: TIER2-zmod2xzmod2-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 2 × ZMod 2) x → Irreducible (minpoly (ZMod 2 × ZMod 2) x)) := by
  refine ⟨(0, 0), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod2xzmod2-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 2 × ZMod 2) x → Irreducible (minpoly (ZMod 2 × ZMod 2) x)) := by
  refine ⟨(0, 0), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod2xzmod2-c0|rw [orderOf_zero]; norm_num
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 2 × ZMod 2) x → Irreducible (minpoly (ZMod 2 × ZMod 2) x)) := by
  refine ⟨(0, 0), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod2xzmod2-c0|tauto
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 2 × ZMod 2) x → Irreducible (minpoly (ZMod 2 × ZMod 2) x)) := by
  refine ⟨(0, 0), ?_⟩
  tauto

-- TAG: TIER2-zmod2xzmod2-c1|decide
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 2 × ZMod 2) x → Irreducible (minpoly (ZMod 2 × ZMod 2) x)) := by
  refine ⟨(1, 0), ?_⟩
  decide

-- TAG: TIER2-zmod2xzmod2-c1|native_decide
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 2 × ZMod 2) x → Irreducible (minpoly (ZMod 2 × ZMod 2) x)) := by
  refine ⟨(1, 0), ?_⟩
  native_decide

-- TAG: TIER2-zmod2xzmod2-c1|norm_num
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 2 × ZMod 2) x → Irreducible (minpoly (ZMod 2 × ZMod 2) x)) := by
  refine ⟨(1, 0), ?_⟩
  norm_num

-- TAG: TIER2-zmod2xzmod2-c1|simp
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 2 × ZMod 2) x → Irreducible (minpoly (ZMod 2 × ZMod 2) x)) := by
  refine ⟨(1, 0), ?_⟩
  simp

-- TAG: TIER2-zmod2xzmod2-c1|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 2 × ZMod 2) x → Irreducible (minpoly (ZMod 2 × ZMod 2) x)) := by
  refine ⟨(1, 0), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod2xzmod2-c1|rw [Ideal.isPrime_iff]; tauto
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 2 × ZMod 2) x → Irreducible (minpoly (ZMod 2 × ZMod 2) x)) := by
  refine ⟨(1, 0), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod2xzmod2-c1|rw [orderOf_zero]; norm_num
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 2 × ZMod 2) x → Irreducible (minpoly (ZMod 2 × ZMod 2) x)) := by
  refine ⟨(1, 0), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod2xzmod2-c1|tauto
example : ∃ {x : B}, ¬ (IsIntegral (ZMod 2 × ZMod 2) x → Irreducible (minpoly (ZMod 2 × ZMod 2) x)) := by
  refine ⟨(1, 0), ?_⟩
  tauto

-- TAG: TIER2-multnat-c0|decide
example : ∃ {x : B}, ¬ (IsIntegral (Multiplicative ℕ) x → Irreducible (minpoly (Multiplicative ℕ) x)) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  decide

-- TAG: TIER2-multnat-c0|native_decide
example : ∃ {x : B}, ¬ (IsIntegral (Multiplicative ℕ) x → Irreducible (minpoly (Multiplicative ℕ) x)) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  native_decide

-- TAG: TIER2-multnat-c0|norm_num
example : ∃ {x : B}, ¬ (IsIntegral (Multiplicative ℕ) x → Irreducible (minpoly (Multiplicative ℕ) x)) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  norm_num

-- TAG: TIER2-multnat-c0|simp
example : ∃ {x : B}, ¬ (IsIntegral (Multiplicative ℕ) x → Irreducible (minpoly (Multiplicative ℕ) x)) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  simp

-- TAG: TIER2-multnat-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {x : B}, ¬ (IsIntegral (Multiplicative ℕ) x → Irreducible (minpoly (Multiplicative ℕ) x)) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-multnat-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ {x : B}, ¬ (IsIntegral (Multiplicative ℕ) x → Irreducible (minpoly (Multiplicative ℕ) x)) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-multnat-c0|rw [orderOf_zero]; norm_num
example : ∃ {x : B}, ¬ (IsIntegral (Multiplicative ℕ) x → Irreducible (minpoly (Multiplicative ℕ) x)) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-multnat-c0|tauto
example : ∃ {x : B}, ¬ (IsIntegral (Multiplicative ℕ) x → Irreducible (minpoly (Multiplicative ℕ) x)) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  tauto

-- TAG: TIER2-multint-c0|decide
example : ∃ {x : B}, ¬ (IsIntegral (Multiplicative ℤ) x → Irreducible (minpoly (Multiplicative ℤ) x)) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  decide

-- TAG: TIER2-multint-c0|native_decide
example : ∃ {x : B}, ¬ (IsIntegral (Multiplicative ℤ) x → Irreducible (minpoly (Multiplicative ℤ) x)) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  native_decide

-- TAG: TIER2-multint-c0|norm_num
example : ∃ {x : B}, ¬ (IsIntegral (Multiplicative ℤ) x → Irreducible (minpoly (Multiplicative ℤ) x)) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  norm_num

-- TAG: TIER2-multint-c0|simp
example : ∃ {x : B}, ¬ (IsIntegral (Multiplicative ℤ) x → Irreducible (minpoly (Multiplicative ℤ) x)) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  simp

-- TAG: TIER2-multint-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {x : B}, ¬ (IsIntegral (Multiplicative ℤ) x → Irreducible (minpoly (Multiplicative ℤ) x)) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-multint-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ {x : B}, ¬ (IsIntegral (Multiplicative ℤ) x → Irreducible (minpoly (Multiplicative ℤ) x)) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-multint-c0|rw [orderOf_zero]; norm_num
example : ∃ {x : B}, ¬ (IsIntegral (Multiplicative ℤ) x → Irreducible (minpoly (Multiplicative ℤ) x)) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-multint-c0|tauto
example : ∃ {x : B}, ¬ (IsIntegral (Multiplicative ℤ) x → Irreducible (minpoly (Multiplicative ℤ) x)) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  tauto

-- TAG: TIER2-matzmod2-c0|decide
example : ∃ {x : B}, ¬ (IsIntegral (Matrix (Fin 2) (Fin 2) (ZMod 2)) x → Irreducible (minpoly (Matrix (Fin 2) (Fin 2) (ZMod 2)) x)) := by
  refine ⟨(0 : Matrix (Fin 2) (Fin 2) (ZMod 2)), ?_⟩
  decide

-- TAG: TIER2-matzmod2-c0|native_decide
example : ∃ {x : B}, ¬ (IsIntegral (Matrix (Fin 2) (Fin 2) (ZMod 2)) x → Irreducible (minpoly (Matrix (Fin 2) (Fin 2) (ZMod 2)) x)) := by
  refine ⟨(0 : Matrix (Fin 2) (Fin 2) (ZMod 2)), ?_⟩
  native_decide

-- TAG: TIER2-matzmod2-c0|norm_num
example : ∃ {x : B}, ¬ (IsIntegral (Matrix (Fin 2) (Fin 2) (ZMod 2)) x → Irreducible (minpoly (Matrix (Fin 2) (Fin 2) (ZMod 2)) x)) := by
  refine ⟨(0 : Matrix (Fin 2) (Fin 2) (ZMod 2)), ?_⟩
  norm_num

-- TAG: TIER2-matzmod2-c0|simp
example : ∃ {x : B}, ¬ (IsIntegral (Matrix (Fin 2) (Fin 2) (ZMod 2)) x → Irreducible (minpoly (Matrix (Fin 2) (Fin 2) (ZMod 2)) x)) := by
  refine ⟨(0 : Matrix (Fin 2) (Fin 2) (ZMod 2)), ?_⟩
  simp

-- TAG: TIER2-matzmod2-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {x : B}, ¬ (IsIntegral (Matrix (Fin 2) (Fin 2) (ZMod 2)) x → Irreducible (minpoly (Matrix (Fin 2) (Fin 2) (ZMod 2)) x)) := by
  refine ⟨(0 : Matrix (Fin 2) (Fin 2) (ZMod 2)), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-matzmod2-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ {x : B}, ¬ (IsIntegral (Matrix (Fin 2) (Fin 2) (ZMod 2)) x → Irreducible (minpoly (Matrix (Fin 2) (Fin 2) (ZMod 2)) x)) := by
  refine ⟨(0 : Matrix (Fin 2) (Fin 2) (ZMod 2)), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-matzmod2-c0|rw [orderOf_zero]; norm_num
example : ∃ {x : B}, ¬ (IsIntegral (Matrix (Fin 2) (Fin 2) (ZMod 2)) x → Irreducible (minpoly (Matrix (Fin 2) (Fin 2) (ZMod 2)) x)) := by
  refine ⟨(0 : Matrix (Fin 2) (Fin 2) (ZMod 2)), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-matzmod2-c0|tauto
example : ∃ {x : B}, ¬ (IsIntegral (Matrix (Fin 2) (Fin 2) (ZMod 2)) x → Irreducible (minpoly (Matrix (Fin 2) (Fin 2) (ZMod 2)) x)) := by
  refine ⟨(0 : Matrix (Fin 2) (Fin 2) (ZMod 2)), ?_⟩
  tauto

-- TAG: TIER2-quaternion-c0|decide
example : ∃ {x : B}, ¬ (IsIntegral (Quaternion ℚ) x → Irreducible (minpoly (Quaternion ℚ) x)) := by
  refine ⟨(⟨0, 1, 0, 0⟩ : Quaternion ℚ), ?_⟩
  decide

-- TAG: TIER2-quaternion-c0|native_decide
example : ∃ {x : B}, ¬ (IsIntegral (Quaternion ℚ) x → Irreducible (minpoly (Quaternion ℚ) x)) := by
  refine ⟨(⟨0, 1, 0, 0⟩ : Quaternion ℚ), ?_⟩
  native_decide

-- TAG: TIER2-quaternion-c0|norm_num
example : ∃ {x : B}, ¬ (IsIntegral (Quaternion ℚ) x → Irreducible (minpoly (Quaternion ℚ) x)) := by
  refine ⟨(⟨0, 1, 0, 0⟩ : Quaternion ℚ), ?_⟩
  norm_num

-- TAG: TIER2-quaternion-c0|simp
example : ∃ {x : B}, ¬ (IsIntegral (Quaternion ℚ) x → Irreducible (minpoly (Quaternion ℚ) x)) := by
  refine ⟨(⟨0, 1, 0, 0⟩ : Quaternion ℚ), ?_⟩
  simp

-- TAG: TIER2-quaternion-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {x : B}, ¬ (IsIntegral (Quaternion ℚ) x → Irreducible (minpoly (Quaternion ℚ) x)) := by
  refine ⟨(⟨0, 1, 0, 0⟩ : Quaternion ℚ), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-quaternion-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ {x : B}, ¬ (IsIntegral (Quaternion ℚ) x → Irreducible (minpoly (Quaternion ℚ) x)) := by
  refine ⟨(⟨0, 1, 0, 0⟩ : Quaternion ℚ), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-quaternion-c0|rw [orderOf_zero]; norm_num
example : ∃ {x : B}, ¬ (IsIntegral (Quaternion ℚ) x → Irreducible (minpoly (Quaternion ℚ) x)) := by
  refine ⟨(⟨0, 1, 0, 0⟩ : Quaternion ℚ), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-quaternion-c0|tauto
example : ∃ {x : B}, ¬ (IsIntegral (Quaternion ℚ) x → Irreducible (minpoly (Quaternion ℚ) x)) := by
  refine ⟨(⟨0, 1, 0, 0⟩ : Quaternion ℚ), ?_⟩
  tauto

-- TAG: TIER2-quaternion-c1|decide
example : ∃ {x : B}, ¬ (IsIntegral (Quaternion ℚ) x → Irreducible (minpoly (Quaternion ℚ) x)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  decide

-- TAG: TIER2-quaternion-c1|native_decide
example : ∃ {x : B}, ¬ (IsIntegral (Quaternion ℚ) x → Irreducible (minpoly (Quaternion ℚ) x)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  native_decide

-- TAG: TIER2-quaternion-c1|norm_num
example : ∃ {x : B}, ¬ (IsIntegral (Quaternion ℚ) x → Irreducible (minpoly (Quaternion ℚ) x)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  norm_num

-- TAG: TIER2-quaternion-c1|simp
example : ∃ {x : B}, ¬ (IsIntegral (Quaternion ℚ) x → Irreducible (minpoly (Quaternion ℚ) x)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  simp

-- TAG: TIER2-quaternion-c1|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {x : B}, ¬ (IsIntegral (Quaternion ℚ) x → Irreducible (minpoly (Quaternion ℚ) x)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-quaternion-c1|rw [Ideal.isPrime_iff]; tauto
example : ∃ {x : B}, ¬ (IsIntegral (Quaternion ℚ) x → Irreducible (minpoly (Quaternion ℚ) x)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-quaternion-c1|rw [orderOf_zero]; norm_num
example : ∃ {x : B}, ¬ (IsIntegral (Quaternion ℚ) x → Irreducible (minpoly (Quaternion ℚ) x)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-quaternion-c1|tauto
example : ∃ {x : B}, ¬ (IsIntegral (Quaternion ℚ) x → Irreducible (minpoly (Quaternion ℚ) x)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  tauto

-- TAG: TIER2-quaternion-c2|decide
example : ∃ {x : B}, ¬ (IsIntegral (Quaternion ℚ) x → Irreducible (minpoly (Quaternion ℚ) x)) := by
  refine ⟨(⟨1, 1, 0, 0⟩ : Quaternion ℚ), ?_⟩
  decide

-- TAG: TIER2-quaternion-c2|native_decide
example : ∃ {x : B}, ¬ (IsIntegral (Quaternion ℚ) x → Irreducible (minpoly (Quaternion ℚ) x)) := by
  refine ⟨(⟨1, 1, 0, 0⟩ : Quaternion ℚ), ?_⟩
  native_decide

-- TAG: TIER2-quaternion-c2|norm_num
example : ∃ {x : B}, ¬ (IsIntegral (Quaternion ℚ) x → Irreducible (minpoly (Quaternion ℚ) x)) := by
  refine ⟨(⟨1, 1, 0, 0⟩ : Quaternion ℚ), ?_⟩
  norm_num

-- TAG: TIER2-quaternion-c2|simp
example : ∃ {x : B}, ¬ (IsIntegral (Quaternion ℚ) x → Irreducible (minpoly (Quaternion ℚ) x)) := by
  refine ⟨(⟨1, 1, 0, 0⟩ : Quaternion ℚ), ?_⟩
  simp

-- TAG: TIER2-quaternion-c2|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {x : B}, ¬ (IsIntegral (Quaternion ℚ) x → Irreducible (minpoly (Quaternion ℚ) x)) := by
  refine ⟨(⟨1, 1, 0, 0⟩ : Quaternion ℚ), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-quaternion-c2|rw [Ideal.isPrime_iff]; tauto
example : ∃ {x : B}, ¬ (IsIntegral (Quaternion ℚ) x → Irreducible (minpoly (Quaternion ℚ) x)) := by
  refine ⟨(⟨1, 1, 0, 0⟩ : Quaternion ℚ), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-quaternion-c2|rw [orderOf_zero]; norm_num
example : ∃ {x : B}, ¬ (IsIntegral (Quaternion ℚ) x → Irreducible (minpoly (Quaternion ℚ) x)) := by
  refine ⟨(⟨1, 1, 0, 0⟩ : Quaternion ℚ), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-quaternion-c2|tauto
example : ∃ {x : B}, ¬ (IsIntegral (Quaternion ℚ) x → Irreducible (minpoly (Quaternion ℚ) x)) := by
  refine ⟨(⟨1, 1, 0, 0⟩ : Quaternion ℚ), ?_⟩
  tauto

-- TAG: TIER2-trivialring-c0|decide
example : ∃ {x : B}, ¬ (IsIntegral PUnit x → Irreducible (minpoly PUnit x)) := by
  refine ⟨PUnit.unit, ?_⟩
  decide

-- TAG: TIER2-trivialring-c0|native_decide
example : ∃ {x : B}, ¬ (IsIntegral PUnit x → Irreducible (minpoly PUnit x)) := by
  refine ⟨PUnit.unit, ?_⟩
  native_decide

-- TAG: TIER2-trivialring-c0|norm_num
example : ∃ {x : B}, ¬ (IsIntegral PUnit x → Irreducible (minpoly PUnit x)) := by
  refine ⟨PUnit.unit, ?_⟩
  norm_num

-- TAG: TIER2-trivialring-c0|simp
example : ∃ {x : B}, ¬ (IsIntegral PUnit x → Irreducible (minpoly PUnit x)) := by
  refine ⟨PUnit.unit, ?_⟩
  simp

-- TAG: TIER2-trivialring-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {x : B}, ¬ (IsIntegral PUnit x → Irreducible (minpoly PUnit x)) := by
  refine ⟨PUnit.unit, ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-trivialring-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ {x : B}, ¬ (IsIntegral PUnit x → Irreducible (minpoly PUnit x)) := by
  refine ⟨PUnit.unit, ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-trivialring-c0|rw [orderOf_zero]; norm_num
example : ∃ {x : B}, ¬ (IsIntegral PUnit x → Irreducible (minpoly PUnit x)) := by
  refine ⟨PUnit.unit, ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-trivialring-c0|tauto
example : ∃ {x : B}, ¬ (IsIntegral PUnit x → Irreducible (minpoly PUnit x)) := by
  refine ⟨PUnit.unit, ?_⟩
  tauto

-- TAG: TIER2-natinf-c0|decide
example : ∃ {x : B}, ¬ (IsIntegral (ℕ∞) x → Irreducible (minpoly (ℕ∞) x)) := by
  refine ⟨(1 : ℕ∞), ?_⟩
  decide

-- TAG: TIER2-natinf-c0|native_decide
example : ∃ {x : B}, ¬ (IsIntegral (ℕ∞) x → Irreducible (minpoly (ℕ∞) x)) := by
  refine ⟨(1 : ℕ∞), ?_⟩
  native_decide

-- TAG: TIER2-natinf-c0|norm_num
example : ∃ {x : B}, ¬ (IsIntegral (ℕ∞) x → Irreducible (minpoly (ℕ∞) x)) := by
  refine ⟨(1 : ℕ∞), ?_⟩
  norm_num

-- TAG: TIER2-natinf-c0|simp
example : ∃ {x : B}, ¬ (IsIntegral (ℕ∞) x → Irreducible (minpoly (ℕ∞) x)) := by
  refine ⟨(1 : ℕ∞), ?_⟩
  simp

-- TAG: TIER2-natinf-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {x : B}, ¬ (IsIntegral (ℕ∞) x → Irreducible (minpoly (ℕ∞) x)) := by
  refine ⟨(1 : ℕ∞), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-natinf-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ {x : B}, ¬ (IsIntegral (ℕ∞) x → Irreducible (minpoly (ℕ∞) x)) := by
  refine ⟨(1 : ℕ∞), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-natinf-c0|rw [orderOf_zero]; norm_num
example : ∃ {x : B}, ¬ (IsIntegral (ℕ∞) x → Irreducible (minpoly (ℕ∞) x)) := by
  refine ⟨(1 : ℕ∞), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-natinf-c0|tauto
example : ∃ {x : B}, ¬ (IsIntegral (ℕ∞) x → Irreducible (minpoly (ℕ∞) x)) := by
  refine ⟨(1 : ℕ∞), ?_⟩
  tauto

-- TAG: TIER2-natinf-c1|decide
example : ∃ {x : B}, ¬ (IsIntegral (ℕ∞) x → Irreducible (minpoly (ℕ∞) x)) := by
  refine ⟨(⊤ : ℕ∞), ?_⟩
  decide

-- TAG: TIER2-natinf-c1|native_decide
example : ∃ {x : B}, ¬ (IsIntegral (ℕ∞) x → Irreducible (minpoly (ℕ∞) x)) := by
  refine ⟨(⊤ : ℕ∞), ?_⟩
  native_decide

-- TAG: TIER2-natinf-c1|norm_num
example : ∃ {x : B}, ¬ (IsIntegral (ℕ∞) x → Irreducible (minpoly (ℕ∞) x)) := by
  refine ⟨(⊤ : ℕ∞), ?_⟩
  norm_num

-- TAG: TIER2-natinf-c1|simp
example : ∃ {x : B}, ¬ (IsIntegral (ℕ∞) x → Irreducible (minpoly (ℕ∞) x)) := by
  refine ⟨(⊤ : ℕ∞), ?_⟩
  simp

-- TAG: TIER2-natinf-c1|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {x : B}, ¬ (IsIntegral (ℕ∞) x → Irreducible (minpoly (ℕ∞) x)) := by
  refine ⟨(⊤ : ℕ∞), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-natinf-c1|rw [Ideal.isPrime_iff]; tauto
example : ∃ {x : B}, ¬ (IsIntegral (ℕ∞) x → Irreducible (minpoly (ℕ∞) x)) := by
  refine ⟨(⊤ : ℕ∞), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-natinf-c1|rw [orderOf_zero]; norm_num
example : ∃ {x : B}, ¬ (IsIntegral (ℕ∞) x → Irreducible (minpoly (ℕ∞) x)) := by
  refine ⟨(⊤ : ℕ∞), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-natinf-c1|tauto
example : ∃ {x : B}, ¬ (IsIntegral (ℕ∞) x → Irreducible (minpoly (ℕ∞) x)) := by
  refine ⟨(⊤ : ℕ∞), ?_⟩
  tauto
