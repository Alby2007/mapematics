import Mathlib
open Polynomial
open scoped Quaternion

-- TAG: TIER1-EXACT
example : ∀ {R : Type u_1} {A : Type u_2} (B : Type u_3) [inst : CommSemiring R] [inst_1 : CommSemiring A] [inst_2 : Semiring B]
  [inst_3 : Algebra R A] [inst_4 : Algebra A B] [inst_5 : Algebra R B] [IsScalarTower R A B] [NoZeroDivisors A]
  [Module.IsTorsionFree A B] [Nontrivial B] (x : A) (p : Polynomial R),
  (Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0 := by
  exact?

-- TAG: TIER1-AESOP
example : ∀ {R : Type u_1} {A : Type u_2} (B : Type u_3) [inst : CommSemiring R] [inst_1 : CommSemiring A] [inst_2 : Semiring B]
  [inst_3 : Algebra R A] [inst_4 : Algebra A B] [inst_5 : Algebra R B] [IsScalarTower R A B] [NoZeroDivisors A]
  [Module.IsTorsionFree A B] [Nontrivial B] (x : A) (p : Polynomial R),
  (Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0 := by
  aesop

-- TAG: TIER2-zmod2-c0|decide
example : ∃ (x : A) (p : Polynomial (ZMod 2)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(0 : ZMod 2), 2, ?_⟩
  decide

-- TAG: TIER2-zmod2-c0|native_decide
example : ∃ (x : A) (p : Polynomial (ZMod 2)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(0 : ZMod 2), 2, ?_⟩
  native_decide

-- TAG: TIER2-zmod2-c0|norm_num
example : ∃ (x : A) (p : Polynomial (ZMod 2)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(0 : ZMod 2), 2, ?_⟩
  norm_num

-- TAG: TIER2-zmod2-c0|simp
example : ∃ (x : A) (p : Polynomial (ZMod 2)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(0 : ZMod 2), 2, ?_⟩
  simp

-- TAG: TIER2-zmod2-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ (x : A) (p : Polynomial (ZMod 2)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(0 : ZMod 2), 2, ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod2-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ (x : A) (p : Polynomial (ZMod 2)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(0 : ZMod 2), 2, ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod2-c0|rw [orderOf_zero]; norm_num
example : ∃ (x : A) (p : Polynomial (ZMod 2)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(0 : ZMod 2), 2, ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod2-c0|tauto
example : ∃ (x : A) (p : Polynomial (ZMod 2)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(0 : ZMod 2), 2, ?_⟩
  tauto

-- TAG: TIER2-zmod2-c1|decide
example : ∃ (x : A) (p : Polynomial (ZMod 2)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(1 : ZMod 2), 2, ?_⟩
  decide

-- TAG: TIER2-zmod2-c1|native_decide
example : ∃ (x : A) (p : Polynomial (ZMod 2)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(1 : ZMod 2), 2, ?_⟩
  native_decide

-- TAG: TIER2-zmod2-c1|norm_num
example : ∃ (x : A) (p : Polynomial (ZMod 2)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(1 : ZMod 2), 2, ?_⟩
  norm_num

-- TAG: TIER2-zmod2-c1|simp
example : ∃ (x : A) (p : Polynomial (ZMod 2)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(1 : ZMod 2), 2, ?_⟩
  simp

-- TAG: TIER2-zmod2-c1|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ (x : A) (p : Polynomial (ZMod 2)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(1 : ZMod 2), 2, ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod2-c1|rw [Ideal.isPrime_iff]; tauto
example : ∃ (x : A) (p : Polynomial (ZMod 2)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(1 : ZMod 2), 2, ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod2-c1|rw [orderOf_zero]; norm_num
example : ∃ (x : A) (p : Polynomial (ZMod 2)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(1 : ZMod 2), 2, ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod2-c1|tauto
example : ∃ (x : A) (p : Polynomial (ZMod 2)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(1 : ZMod 2), 2, ?_⟩
  tauto

-- TAG: TIER2-zmod3-c0|decide
example : ∃ (x : A) (p : Polynomial (ZMod 3)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(0 : ZMod 3), 2, ?_⟩
  decide

-- TAG: TIER2-zmod3-c0|native_decide
example : ∃ (x : A) (p : Polynomial (ZMod 3)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(0 : ZMod 3), 2, ?_⟩
  native_decide

-- TAG: TIER2-zmod3-c0|norm_num
example : ∃ (x : A) (p : Polynomial (ZMod 3)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(0 : ZMod 3), 2, ?_⟩
  norm_num

-- TAG: TIER2-zmod3-c0|simp
example : ∃ (x : A) (p : Polynomial (ZMod 3)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(0 : ZMod 3), 2, ?_⟩
  simp

-- TAG: TIER2-zmod3-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ (x : A) (p : Polynomial (ZMod 3)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(0 : ZMod 3), 2, ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod3-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ (x : A) (p : Polynomial (ZMod 3)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(0 : ZMod 3), 2, ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod3-c0|rw [orderOf_zero]; norm_num
example : ∃ (x : A) (p : Polynomial (ZMod 3)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(0 : ZMod 3), 2, ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod3-c0|tauto
example : ∃ (x : A) (p : Polynomial (ZMod 3)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(0 : ZMod 3), 2, ?_⟩
  tauto

-- TAG: TIER2-zmod3-c1|decide
example : ∃ (x : A) (p : Polynomial (ZMod 3)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(0 : ZMod 3), 3, ?_⟩
  decide

-- TAG: TIER2-zmod3-c1|native_decide
example : ∃ (x : A) (p : Polynomial (ZMod 3)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(0 : ZMod 3), 3, ?_⟩
  native_decide

-- TAG: TIER2-zmod3-c1|norm_num
example : ∃ (x : A) (p : Polynomial (ZMod 3)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(0 : ZMod 3), 3, ?_⟩
  norm_num

-- TAG: TIER2-zmod3-c1|simp
example : ∃ (x : A) (p : Polynomial (ZMod 3)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(0 : ZMod 3), 3, ?_⟩
  simp

-- TAG: TIER2-zmod3-c1|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ (x : A) (p : Polynomial (ZMod 3)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(0 : ZMod 3), 3, ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod3-c1|rw [Ideal.isPrime_iff]; tauto
example : ∃ (x : A) (p : Polynomial (ZMod 3)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(0 : ZMod 3), 3, ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod3-c1|rw [orderOf_zero]; norm_num
example : ∃ (x : A) (p : Polynomial (ZMod 3)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(0 : ZMod 3), 3, ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod3-c1|tauto
example : ∃ (x : A) (p : Polynomial (ZMod 3)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(0 : ZMod 3), 3, ?_⟩
  tauto

-- TAG: TIER2-zmod3-c2|decide
example : ∃ (x : A) (p : Polynomial (ZMod 3)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(2 : ZMod 3), 2, ?_⟩
  decide

-- TAG: TIER2-zmod3-c2|native_decide
example : ∃ (x : A) (p : Polynomial (ZMod 3)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(2 : ZMod 3), 2, ?_⟩
  native_decide

-- TAG: TIER2-zmod3-c2|norm_num
example : ∃ (x : A) (p : Polynomial (ZMod 3)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(2 : ZMod 3), 2, ?_⟩
  norm_num

-- TAG: TIER2-zmod3-c2|simp
example : ∃ (x : A) (p : Polynomial (ZMod 3)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(2 : ZMod 3), 2, ?_⟩
  simp

-- TAG: TIER2-zmod3-c2|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ (x : A) (p : Polynomial (ZMod 3)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(2 : ZMod 3), 2, ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod3-c2|rw [Ideal.isPrime_iff]; tauto
example : ∃ (x : A) (p : Polynomial (ZMod 3)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(2 : ZMod 3), 2, ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod3-c2|rw [orderOf_zero]; norm_num
example : ∃ (x : A) (p : Polynomial (ZMod 3)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(2 : ZMod 3), 2, ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod3-c2|tauto
example : ∃ (x : A) (p : Polynomial (ZMod 3)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(2 : ZMod 3), 2, ?_⟩
  tauto

-- TAG: TIER2-zmod3-c3|decide
example : ∃ (x : A) (p : Polynomial (ZMod 3)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(2 : ZMod 3), 3, ?_⟩
  decide

-- TAG: TIER2-zmod3-c3|native_decide
example : ∃ (x : A) (p : Polynomial (ZMod 3)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(2 : ZMod 3), 3, ?_⟩
  native_decide

-- TAG: TIER2-zmod3-c3|norm_num
example : ∃ (x : A) (p : Polynomial (ZMod 3)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(2 : ZMod 3), 3, ?_⟩
  norm_num

-- TAG: TIER2-zmod3-c3|simp
example : ∃ (x : A) (p : Polynomial (ZMod 3)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(2 : ZMod 3), 3, ?_⟩
  simp

-- TAG: TIER2-zmod3-c3|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ (x : A) (p : Polynomial (ZMod 3)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(2 : ZMod 3), 3, ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod3-c3|rw [Ideal.isPrime_iff]; tauto
example : ∃ (x : A) (p : Polynomial (ZMod 3)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(2 : ZMod 3), 3, ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod3-c3|rw [orderOf_zero]; norm_num
example : ∃ (x : A) (p : Polynomial (ZMod 3)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(2 : ZMod 3), 3, ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod3-c3|tauto
example : ∃ (x : A) (p : Polynomial (ZMod 3)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(2 : ZMod 3), 3, ?_⟩
  tauto

-- TAG: TIER2-zmod4-c0|decide
example : ∃ (x : A) (p : Polynomial (ZMod 4)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(0 : ZMod 4), 2, ?_⟩
  decide

-- TAG: TIER2-zmod4-c0|native_decide
example : ∃ (x : A) (p : Polynomial (ZMod 4)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(0 : ZMod 4), 2, ?_⟩
  native_decide

-- TAG: TIER2-zmod4-c0|norm_num
example : ∃ (x : A) (p : Polynomial (ZMod 4)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(0 : ZMod 4), 2, ?_⟩
  norm_num

-- TAG: TIER2-zmod4-c0|simp
example : ∃ (x : A) (p : Polynomial (ZMod 4)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(0 : ZMod 4), 2, ?_⟩
  simp

-- TAG: TIER2-zmod4-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ (x : A) (p : Polynomial (ZMod 4)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(0 : ZMod 4), 2, ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod4-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ (x : A) (p : Polynomial (ZMod 4)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(0 : ZMod 4), 2, ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod4-c0|rw [orderOf_zero]; norm_num
example : ∃ (x : A) (p : Polynomial (ZMod 4)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(0 : ZMod 4), 2, ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod4-c0|tauto
example : ∃ (x : A) (p : Polynomial (ZMod 4)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(0 : ZMod 4), 2, ?_⟩
  tauto

-- TAG: TIER2-zmod4-c1|decide
example : ∃ (x : A) (p : Polynomial (ZMod 4)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(2 : ZMod 4), 2, ?_⟩
  decide

-- TAG: TIER2-zmod4-c1|native_decide
example : ∃ (x : A) (p : Polynomial (ZMod 4)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(2 : ZMod 4), 2, ?_⟩
  native_decide

-- TAG: TIER2-zmod4-c1|norm_num
example : ∃ (x : A) (p : Polynomial (ZMod 4)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(2 : ZMod 4), 2, ?_⟩
  norm_num

-- TAG: TIER2-zmod4-c1|simp
example : ∃ (x : A) (p : Polynomial (ZMod 4)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(2 : ZMod 4), 2, ?_⟩
  simp

-- TAG: TIER2-zmod4-c1|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ (x : A) (p : Polynomial (ZMod 4)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(2 : ZMod 4), 2, ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod4-c1|rw [Ideal.isPrime_iff]; tauto
example : ∃ (x : A) (p : Polynomial (ZMod 4)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(2 : ZMod 4), 2, ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod4-c1|rw [orderOf_zero]; norm_num
example : ∃ (x : A) (p : Polynomial (ZMod 4)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(2 : ZMod 4), 2, ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod4-c1|tauto
example : ∃ (x : A) (p : Polynomial (ZMod 4)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(2 : ZMod 4), 2, ?_⟩
  tauto

-- TAG: TIER2-zmod6-c0|decide
example : ∃ (x : A) (p : Polynomial (ZMod 6)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(0 : ZMod 6), 2, ?_⟩
  decide

-- TAG: TIER2-zmod6-c0|native_decide
example : ∃ (x : A) (p : Polynomial (ZMod 6)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(0 : ZMod 6), 2, ?_⟩
  native_decide

-- TAG: TIER2-zmod6-c0|norm_num
example : ∃ (x : A) (p : Polynomial (ZMod 6)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(0 : ZMod 6), 2, ?_⟩
  norm_num

-- TAG: TIER2-zmod6-c0|simp
example : ∃ (x : A) (p : Polynomial (ZMod 6)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(0 : ZMod 6), 2, ?_⟩
  simp

-- TAG: TIER2-zmod6-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ (x : A) (p : Polynomial (ZMod 6)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(0 : ZMod 6), 2, ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod6-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ (x : A) (p : Polynomial (ZMod 6)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(0 : ZMod 6), 2, ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod6-c0|rw [orderOf_zero]; norm_num
example : ∃ (x : A) (p : Polynomial (ZMod 6)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(0 : ZMod 6), 2, ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod6-c0|tauto
example : ∃ (x : A) (p : Polynomial (ZMod 6)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(0 : ZMod 6), 2, ?_⟩
  tauto

-- TAG: TIER2-zmod6-c1|decide
example : ∃ (x : A) (p : Polynomial (ZMod 6)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(0 : ZMod 6), 3, ?_⟩
  decide

-- TAG: TIER2-zmod6-c1|native_decide
example : ∃ (x : A) (p : Polynomial (ZMod 6)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(0 : ZMod 6), 3, ?_⟩
  native_decide

-- TAG: TIER2-zmod6-c1|norm_num
example : ∃ (x : A) (p : Polynomial (ZMod 6)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(0 : ZMod 6), 3, ?_⟩
  norm_num

-- TAG: TIER2-zmod6-c1|simp
example : ∃ (x : A) (p : Polynomial (ZMod 6)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(0 : ZMod 6), 3, ?_⟩
  simp

-- TAG: TIER2-zmod6-c1|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ (x : A) (p : Polynomial (ZMod 6)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(0 : ZMod 6), 3, ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod6-c1|rw [Ideal.isPrime_iff]; tauto
example : ∃ (x : A) (p : Polynomial (ZMod 6)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(0 : ZMod 6), 3, ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod6-c1|rw [orderOf_zero]; norm_num
example : ∃ (x : A) (p : Polynomial (ZMod 6)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(0 : ZMod 6), 3, ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod6-c1|tauto
example : ∃ (x : A) (p : Polynomial (ZMod 6)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(0 : ZMod 6), 3, ?_⟩
  tauto

-- TAG: TIER2-zmod6-c2|decide
example : ∃ (x : A) (p : Polynomial (ZMod 6)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(2 : ZMod 6), 2, ?_⟩
  decide

-- TAG: TIER2-zmod6-c2|native_decide
example : ∃ (x : A) (p : Polynomial (ZMod 6)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(2 : ZMod 6), 2, ?_⟩
  native_decide

-- TAG: TIER2-zmod6-c2|norm_num
example : ∃ (x : A) (p : Polynomial (ZMod 6)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(2 : ZMod 6), 2, ?_⟩
  norm_num

-- TAG: TIER2-zmod6-c2|simp
example : ∃ (x : A) (p : Polynomial (ZMod 6)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(2 : ZMod 6), 2, ?_⟩
  simp

-- TAG: TIER2-zmod6-c2|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ (x : A) (p : Polynomial (ZMod 6)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(2 : ZMod 6), 2, ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod6-c2|rw [Ideal.isPrime_iff]; tauto
example : ∃ (x : A) (p : Polynomial (ZMod 6)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(2 : ZMod 6), 2, ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod6-c2|rw [orderOf_zero]; norm_num
example : ∃ (x : A) (p : Polynomial (ZMod 6)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(2 : ZMod 6), 2, ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod6-c2|tauto
example : ∃ (x : A) (p : Polynomial (ZMod 6)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(2 : ZMod 6), 2, ?_⟩
  tauto

-- TAG: TIER2-zmod6-c3|decide
example : ∃ (x : A) (p : Polynomial (ZMod 6)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(2 : ZMod 6), 3, ?_⟩
  decide

-- TAG: TIER2-zmod6-c3|native_decide
example : ∃ (x : A) (p : Polynomial (ZMod 6)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(2 : ZMod 6), 3, ?_⟩
  native_decide

-- TAG: TIER2-zmod6-c3|norm_num
example : ∃ (x : A) (p : Polynomial (ZMod 6)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(2 : ZMod 6), 3, ?_⟩
  norm_num

-- TAG: TIER2-zmod6-c3|simp
example : ∃ (x : A) (p : Polynomial (ZMod 6)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(2 : ZMod 6), 3, ?_⟩
  simp

-- TAG: TIER2-zmod6-c3|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ (x : A) (p : Polynomial (ZMod 6)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(2 : ZMod 6), 3, ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod6-c3|rw [Ideal.isPrime_iff]; tauto
example : ∃ (x : A) (p : Polynomial (ZMod 6)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(2 : ZMod 6), 3, ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod6-c3|rw [orderOf_zero]; norm_num
example : ∃ (x : A) (p : Polynomial (ZMod 6)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(2 : ZMod 6), 3, ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod6-c3|tauto
example : ∃ (x : A) (p : Polynomial (ZMod 6)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(2 : ZMod 6), 3, ?_⟩
  tauto

-- TAG: TIER2-zmod8-c0|decide
example : ∃ (x : A) (p : Polynomial (ZMod 8)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(0 : ZMod 8), (Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  decide

-- TAG: TIER2-zmod8-c0|native_decide
example : ∃ (x : A) (p : Polynomial (ZMod 8)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(0 : ZMod 8), (Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  native_decide

-- TAG: TIER2-zmod8-c0|norm_num
example : ∃ (x : A) (p : Polynomial (ZMod 8)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(0 : ZMod 8), (Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  norm_num

-- TAG: TIER2-zmod8-c0|simp
example : ∃ (x : A) (p : Polynomial (ZMod 8)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(0 : ZMod 8), (Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  simp

-- TAG: TIER2-zmod8-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ (x : A) (p : Polynomial (ZMod 8)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(0 : ZMod 8), (Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod8-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ (x : A) (p : Polynomial (ZMod 8)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(0 : ZMod 8), (Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod8-c0|rw [orderOf_zero]; norm_num
example : ∃ (x : A) (p : Polynomial (ZMod 8)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(0 : ZMod 8), (Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod8-c0|tauto
example : ∃ (x : A) (p : Polynomial (ZMod 8)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(0 : ZMod 8), (Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  tauto

-- TAG: TIER2-zmod8-c1|decide
example : ∃ (x : A) (p : Polynomial (ZMod 8)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(2 : ZMod 8), (Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  decide

-- TAG: TIER2-zmod8-c1|native_decide
example : ∃ (x : A) (p : Polynomial (ZMod 8)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(2 : ZMod 8), (Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  native_decide

-- TAG: TIER2-zmod8-c1|norm_num
example : ∃ (x : A) (p : Polynomial (ZMod 8)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(2 : ZMod 8), (Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  norm_num

-- TAG: TIER2-zmod8-c1|simp
example : ∃ (x : A) (p : Polynomial (ZMod 8)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(2 : ZMod 8), (Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  simp

-- TAG: TIER2-zmod8-c1|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ (x : A) (p : Polynomial (ZMod 8)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(2 : ZMod 8), (Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod8-c1|rw [Ideal.isPrime_iff]; tauto
example : ∃ (x : A) (p : Polynomial (ZMod 8)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(2 : ZMod 8), (Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod8-c1|rw [orderOf_zero]; norm_num
example : ∃ (x : A) (p : Polynomial (ZMod 8)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(2 : ZMod 8), (Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod8-c1|tauto
example : ∃ (x : A) (p : Polynomial (ZMod 8)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(2 : ZMod 8), (Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  tauto

-- TAG: TIER2-quaternion-c0|decide
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨0, 1, 0, 0⟩ : Quaternion ℚ), (Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  decide

-- TAG: TIER2-quaternion-c0|native_decide
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨0, 1, 0, 0⟩ : Quaternion ℚ), (Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  native_decide

-- TAG: TIER2-quaternion-c0|norm_num
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨0, 1, 0, 0⟩ : Quaternion ℚ), (Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  norm_num

-- TAG: TIER2-quaternion-c0|simp
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨0, 1, 0, 0⟩ : Quaternion ℚ), (Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  simp

-- TAG: TIER2-quaternion-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨0, 1, 0, 0⟩ : Quaternion ℚ), (Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-quaternion-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨0, 1, 0, 0⟩ : Quaternion ℚ), (Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-quaternion-c0|rw [orderOf_zero]; norm_num
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨0, 1, 0, 0⟩ : Quaternion ℚ), (Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-quaternion-c0|tauto
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨0, 1, 0, 0⟩ : Quaternion ℚ), (Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  tauto

-- TAG: TIER2-quaternion-c1|decide
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨0, 1, 0, 0⟩ : Quaternion ℚ), (Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  decide

-- TAG: TIER2-quaternion-c1|native_decide
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨0, 1, 0, 0⟩ : Quaternion ℚ), (Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  native_decide

-- TAG: TIER2-quaternion-c1|norm_num
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨0, 1, 0, 0⟩ : Quaternion ℚ), (Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  norm_num

-- TAG: TIER2-quaternion-c1|simp
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨0, 1, 0, 0⟩ : Quaternion ℚ), (Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  simp

-- TAG: TIER2-quaternion-c1|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨0, 1, 0, 0⟩ : Quaternion ℚ), (Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-quaternion-c1|rw [Ideal.isPrime_iff]; tauto
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨0, 1, 0, 0⟩ : Quaternion ℚ), (Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-quaternion-c1|rw [orderOf_zero]; norm_num
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨0, 1, 0, 0⟩ : Quaternion ℚ), (Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-quaternion-c1|tauto
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨0, 1, 0, 0⟩ : Quaternion ℚ), (Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  tauto

-- TAG: TIER2-quaternion-c2|decide
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  decide

-- TAG: TIER2-quaternion-c2|native_decide
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  native_decide

-- TAG: TIER2-quaternion-c2|norm_num
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  norm_num

-- TAG: TIER2-quaternion-c2|simp
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  simp

-- TAG: TIER2-quaternion-c2|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-quaternion-c2|rw [Ideal.isPrime_iff]; tauto
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-quaternion-c2|rw [orderOf_zero]; norm_num
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-quaternion-c2|tauto
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  tauto

-- TAG: TIER2-quaternion-c3|decide
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  decide

-- TAG: TIER2-quaternion-c3|native_decide
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  native_decide

-- TAG: TIER2-quaternion-c3|norm_num
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  norm_num

-- TAG: TIER2-quaternion-c3|simp
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  simp

-- TAG: TIER2-quaternion-c3|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-quaternion-c3|rw [Ideal.isPrime_iff]; tauto
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-quaternion-c3|rw [orderOf_zero]; norm_num
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-quaternion-c3|tauto
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  tauto

-- TAG: TIER2-quaternion-c4|decide
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨1, 1, 0, 0⟩ : Quaternion ℚ), (Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  decide

-- TAG: TIER2-quaternion-c4|native_decide
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨1, 1, 0, 0⟩ : Quaternion ℚ), (Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  native_decide

-- TAG: TIER2-quaternion-c4|norm_num
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨1, 1, 0, 0⟩ : Quaternion ℚ), (Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  norm_num

-- TAG: TIER2-quaternion-c4|simp
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨1, 1, 0, 0⟩ : Quaternion ℚ), (Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  simp

-- TAG: TIER2-quaternion-c4|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨1, 1, 0, 0⟩ : Quaternion ℚ), (Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-quaternion-c4|rw [Ideal.isPrime_iff]; tauto
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨1, 1, 0, 0⟩ : Quaternion ℚ), (Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-quaternion-c4|rw [orderOf_zero]; norm_num
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨1, 1, 0, 0⟩ : Quaternion ℚ), (Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-quaternion-c4|tauto
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨1, 1, 0, 0⟩ : Quaternion ℚ), (Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  tauto

-- TAG: TIER2-quaternion-c5|decide
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨1, 1, 0, 0⟩ : Quaternion ℚ), (Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  decide

-- TAG: TIER2-quaternion-c5|native_decide
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨1, 1, 0, 0⟩ : Quaternion ℚ), (Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  native_decide

-- TAG: TIER2-quaternion-c5|norm_num
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨1, 1, 0, 0⟩ : Quaternion ℚ), (Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  norm_num

-- TAG: TIER2-quaternion-c5|simp
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨1, 1, 0, 0⟩ : Quaternion ℚ), (Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  simp

-- TAG: TIER2-quaternion-c5|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨1, 1, 0, 0⟩ : Quaternion ℚ), (Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-quaternion-c5|rw [Ideal.isPrime_iff]; tauto
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨1, 1, 0, 0⟩ : Quaternion ℚ), (Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-quaternion-c5|rw [orderOf_zero]; norm_num
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨1, 1, 0, 0⟩ : Quaternion ℚ), (Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-quaternion-c5|tauto
example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨1, 1, 0, 0⟩ : Quaternion ℚ), (Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  tauto
