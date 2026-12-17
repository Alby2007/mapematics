import Mathlib
set_option maxErrors 1000000
open Polynomial
open scoped Quaternion

-- TAG: TIER1-EXACT
example : ∀ {p : ℕ} {G : Type u_1} [inst : Group G], IsPGroup p G → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial G] , Nontrivial ↥(Subgroup.center G) := by
  exact?

-- TAG: TIER1-AESOP
example : ∀ {p : ℕ} {G : Type u_1} [inst : Group G], IsPGroup p G → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial G] , Nontrivial ↥(Subgroup.center G) := by
  aesop

-- TAG: TIER2-zmod2-c0|decide
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 2) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 2)] , Nontrivial ↥(Subgroup.center (ZMod 2))) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  decide

-- TAG: TIER2-zmod2-c0|native_decide
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 2) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 2)] , Nontrivial ↥(Subgroup.center (ZMod 2))) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  native_decide

-- TAG: TIER2-zmod2-c0|norm_num
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 2) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 2)] , Nontrivial ↥(Subgroup.center (ZMod 2))) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  norm_num

-- TAG: TIER2-zmod2-c0|simp
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 2) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 2)] , Nontrivial ↥(Subgroup.center (ZMod 2))) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  simp

-- TAG: TIER2-zmod2-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 2) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 2)] , Nontrivial ↥(Subgroup.center (ZMod 2))) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod2-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 2) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 2)] , Nontrivial ↥(Subgroup.center (ZMod 2))) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod2-c0|rw [orderOf_zero]; norm_num
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 2) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 2)] , Nontrivial ↥(Subgroup.center (ZMod 2))) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod2-c0|tauto
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 2) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 2)] , Nontrivial ↥(Subgroup.center (ZMod 2))) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  tauto

-- TAG: TIER2-zmod3-c0|decide
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 3) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 3)] , Nontrivial ↥(Subgroup.center (ZMod 3))) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  decide

-- TAG: TIER2-zmod3-c0|native_decide
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 3) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 3)] , Nontrivial ↥(Subgroup.center (ZMod 3))) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  native_decide

-- TAG: TIER2-zmod3-c0|norm_num
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 3) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 3)] , Nontrivial ↥(Subgroup.center (ZMod 3))) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  norm_num

-- TAG: TIER2-zmod3-c0|simp
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 3) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 3)] , Nontrivial ↥(Subgroup.center (ZMod 3))) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  simp

-- TAG: TIER2-zmod3-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 3) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 3)] , Nontrivial ↥(Subgroup.center (ZMod 3))) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod3-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 3) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 3)] , Nontrivial ↥(Subgroup.center (ZMod 3))) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod3-c0|rw [orderOf_zero]; norm_num
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 3) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 3)] , Nontrivial ↥(Subgroup.center (ZMod 3))) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod3-c0|tauto
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 3) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 3)] , Nontrivial ↥(Subgroup.center (ZMod 3))) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  tauto

-- TAG: TIER2-zmod3-c1|decide
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 3) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 3)] , Nontrivial ↥(Subgroup.center (ZMod 3))) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨3, ?_⟩
  decide

-- TAG: TIER2-zmod3-c1|native_decide
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 3) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 3)] , Nontrivial ↥(Subgroup.center (ZMod 3))) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨3, ?_⟩
  native_decide

-- TAG: TIER2-zmod3-c1|norm_num
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 3) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 3)] , Nontrivial ↥(Subgroup.center (ZMod 3))) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨3, ?_⟩
  norm_num

-- TAG: TIER2-zmod3-c1|simp
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 3) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 3)] , Nontrivial ↥(Subgroup.center (ZMod 3))) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨3, ?_⟩
  simp

-- TAG: TIER2-zmod3-c1|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 3) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 3)] , Nontrivial ↥(Subgroup.center (ZMod 3))) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨3, ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod3-c1|rw [Ideal.isPrime_iff]; tauto
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 3) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 3)] , Nontrivial ↥(Subgroup.center (ZMod 3))) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨3, ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod3-c1|rw [orderOf_zero]; norm_num
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 3) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 3)] , Nontrivial ↥(Subgroup.center (ZMod 3))) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨3, ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod3-c1|tauto
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 3) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 3)] , Nontrivial ↥(Subgroup.center (ZMod 3))) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨3, ?_⟩
  tauto

-- TAG: TIER2-zmod4-c0|decide
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 4) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 4)] , Nontrivial ↥(Subgroup.center (ZMod 4))) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  decide

-- TAG: TIER2-zmod4-c0|native_decide
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 4) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 4)] , Nontrivial ↥(Subgroup.center (ZMod 4))) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  native_decide

-- TAG: TIER2-zmod4-c0|norm_num
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 4) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 4)] , Nontrivial ↥(Subgroup.center (ZMod 4))) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  norm_num

-- TAG: TIER2-zmod4-c0|simp
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 4) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 4)] , Nontrivial ↥(Subgroup.center (ZMod 4))) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  simp

-- TAG: TIER2-zmod4-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 4) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 4)] , Nontrivial ↥(Subgroup.center (ZMod 4))) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod4-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 4) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 4)] , Nontrivial ↥(Subgroup.center (ZMod 4))) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod4-c0|rw [orderOf_zero]; norm_num
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 4) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 4)] , Nontrivial ↥(Subgroup.center (ZMod 4))) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod4-c0|tauto
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 4) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 4)] , Nontrivial ↥(Subgroup.center (ZMod 4))) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  tauto

-- TAG: TIER2-zmod6-c0|decide
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 6) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 6)] , Nontrivial ↥(Subgroup.center (ZMod 6))) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  decide

-- TAG: TIER2-zmod6-c0|native_decide
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 6) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 6)] , Nontrivial ↥(Subgroup.center (ZMod 6))) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  native_decide

-- TAG: TIER2-zmod6-c0|norm_num
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 6) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 6)] , Nontrivial ↥(Subgroup.center (ZMod 6))) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  norm_num

-- TAG: TIER2-zmod6-c0|simp
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 6) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 6)] , Nontrivial ↥(Subgroup.center (ZMod 6))) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  simp

-- TAG: TIER2-zmod6-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 6) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 6)] , Nontrivial ↥(Subgroup.center (ZMod 6))) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod6-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 6) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 6)] , Nontrivial ↥(Subgroup.center (ZMod 6))) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod6-c0|rw [orderOf_zero]; norm_num
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 6) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 6)] , Nontrivial ↥(Subgroup.center (ZMod 6))) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod6-c0|tauto
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 6) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 6)] , Nontrivial ↥(Subgroup.center (ZMod 6))) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  tauto

-- TAG: TIER2-zmod6-c1|decide
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 6) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 6)] , Nontrivial ↥(Subgroup.center (ZMod 6))) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨3, ?_⟩
  decide

-- TAG: TIER2-zmod6-c1|native_decide
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 6) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 6)] , Nontrivial ↥(Subgroup.center (ZMod 6))) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨3, ?_⟩
  native_decide

-- TAG: TIER2-zmod6-c1|norm_num
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 6) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 6)] , Nontrivial ↥(Subgroup.center (ZMod 6))) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨3, ?_⟩
  norm_num

-- TAG: TIER2-zmod6-c1|simp
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 6) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 6)] , Nontrivial ↥(Subgroup.center (ZMod 6))) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨3, ?_⟩
  simp

-- TAG: TIER2-zmod6-c1|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 6) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 6)] , Nontrivial ↥(Subgroup.center (ZMod 6))) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨3, ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod6-c1|rw [Ideal.isPrime_iff]; tauto
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 6) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 6)] , Nontrivial ↥(Subgroup.center (ZMod 6))) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨3, ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod6-c1|rw [orderOf_zero]; norm_num
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 6) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 6)] , Nontrivial ↥(Subgroup.center (ZMod 6))) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨3, ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod6-c1|tauto
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 6) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 6)] , Nontrivial ↥(Subgroup.center (ZMod 6))) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨3, ?_⟩
  tauto

-- TAG: TIER2-zmod8-c0|decide
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 8) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 8)] , Nontrivial ↥(Subgroup.center (ZMod 8))) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  decide

-- TAG: TIER2-zmod8-c0|native_decide
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 8) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 8)] , Nontrivial ↥(Subgroup.center (ZMod 8))) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  native_decide

-- TAG: TIER2-zmod8-c0|norm_num
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 8) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 8)] , Nontrivial ↥(Subgroup.center (ZMod 8))) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  norm_num

-- TAG: TIER2-zmod8-c0|simp
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 8) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 8)] , Nontrivial ↥(Subgroup.center (ZMod 8))) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  simp

-- TAG: TIER2-zmod8-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 8) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 8)] , Nontrivial ↥(Subgroup.center (ZMod 8))) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod8-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 8) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 8)] , Nontrivial ↥(Subgroup.center (ZMod 8))) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod8-c0|rw [orderOf_zero]; norm_num
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 8) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 8)] , Nontrivial ↥(Subgroup.center (ZMod 8))) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod8-c0|tauto
example : ∃ {p : ℕ}, ¬ (IsPGroup p (ZMod 8) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (ZMod 8)] , Nontrivial ↥(Subgroup.center (ZMod 8))) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  tauto

-- TAG: TIER2-quaternion-c0|decide
example : ∃ {p : ℕ}, ¬ (IsPGroup p (Quaternion ℚ) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (Quaternion ℚ)] , Nontrivial ↥(Subgroup.center (Quaternion ℚ))) := by
  refine ⟨(Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  decide

-- TAG: TIER2-quaternion-c0|native_decide
example : ∃ {p : ℕ}, ¬ (IsPGroup p (Quaternion ℚ) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (Quaternion ℚ)] , Nontrivial ↥(Subgroup.center (Quaternion ℚ))) := by
  refine ⟨(Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  native_decide

-- TAG: TIER2-quaternion-c0|norm_num
example : ∃ {p : ℕ}, ¬ (IsPGroup p (Quaternion ℚ) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (Quaternion ℚ)] , Nontrivial ↥(Subgroup.center (Quaternion ℚ))) := by
  refine ⟨(Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  norm_num

-- TAG: TIER2-quaternion-c0|simp
example : ∃ {p : ℕ}, ¬ (IsPGroup p (Quaternion ℚ) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (Quaternion ℚ)] , Nontrivial ↥(Subgroup.center (Quaternion ℚ))) := by
  refine ⟨(Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  simp

-- TAG: TIER2-quaternion-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {p : ℕ}, ¬ (IsPGroup p (Quaternion ℚ) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (Quaternion ℚ)] , Nontrivial ↥(Subgroup.center (Quaternion ℚ))) := by
  refine ⟨(Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-quaternion-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ {p : ℕ}, ¬ (IsPGroup p (Quaternion ℚ) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (Quaternion ℚ)] , Nontrivial ↥(Subgroup.center (Quaternion ℚ))) := by
  refine ⟨(Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-quaternion-c0|rw [orderOf_zero]; norm_num
example : ∃ {p : ℕ}, ¬ (IsPGroup p (Quaternion ℚ) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (Quaternion ℚ)] , Nontrivial ↥(Subgroup.center (Quaternion ℚ))) := by
  refine ⟨(Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-quaternion-c0|tauto
example : ∃ {p : ℕ}, ¬ (IsPGroup p (Quaternion ℚ) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (Quaternion ℚ)] , Nontrivial ↥(Subgroup.center (Quaternion ℚ))) := by
  refine ⟨(Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  tauto

-- TAG: TIER2-quaternion-c1|decide
example : ∃ {p : ℕ}, ¬ (IsPGroup p (Quaternion ℚ) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (Quaternion ℚ)] , Nontrivial ↥(Subgroup.center (Quaternion ℚ))) := by
  refine ⟨(Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  decide

-- TAG: TIER2-quaternion-c1|native_decide
example : ∃ {p : ℕ}, ¬ (IsPGroup p (Quaternion ℚ) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (Quaternion ℚ)] , Nontrivial ↥(Subgroup.center (Quaternion ℚ))) := by
  refine ⟨(Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  native_decide

-- TAG: TIER2-quaternion-c1|norm_num
example : ∃ {p : ℕ}, ¬ (IsPGroup p (Quaternion ℚ) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (Quaternion ℚ)] , Nontrivial ↥(Subgroup.center (Quaternion ℚ))) := by
  refine ⟨(Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  norm_num

-- TAG: TIER2-quaternion-c1|simp
example : ∃ {p : ℕ}, ¬ (IsPGroup p (Quaternion ℚ) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (Quaternion ℚ)] , Nontrivial ↥(Subgroup.center (Quaternion ℚ))) := by
  refine ⟨(Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  simp

-- TAG: TIER2-quaternion-c1|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {p : ℕ}, ¬ (IsPGroup p (Quaternion ℚ) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (Quaternion ℚ)] , Nontrivial ↥(Subgroup.center (Quaternion ℚ))) := by
  refine ⟨(Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-quaternion-c1|rw [Ideal.isPrime_iff]; tauto
example : ∃ {p : ℕ}, ¬ (IsPGroup p (Quaternion ℚ) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (Quaternion ℚ)] , Nontrivial ↥(Subgroup.center (Quaternion ℚ))) := by
  refine ⟨(Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-quaternion-c1|rw [orderOf_zero]; norm_num
example : ∃ {p : ℕ}, ¬ (IsPGroup p (Quaternion ℚ) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (Quaternion ℚ)] , Nontrivial ↥(Subgroup.center (Quaternion ℚ))) := by
  refine ⟨(Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-quaternion-c1|tauto
example : ∃ {p : ℕ}, ¬ (IsPGroup p (Quaternion ℚ) → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial (Quaternion ℚ)] , Nontrivial ↥(Subgroup.center (Quaternion ℚ))) := by
  refine ⟨(Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  tauto
