import Mathlib
set_option maxErrors 1000000
open Polynomial
open scoped Quaternion

-- TAG: TIER1-EXACT
example : ∀ {p : ℕ} {G : Type u_1} [inst : DivisionMonoid G] [Fact (Nat.Prime p)], Nat.card G = p ^ 2 → IsMulCommutative G := by
  exact?

-- TAG: TIER1-AESOP
example : ∀ {p : ℕ} {G : Type u_1} [inst : DivisionMonoid G] [Fact (Nat.Prime p)], Nat.card G = p ^ 2 → IsMulCommutative G := by
  aesop

-- TAG: TIER2-zmod2-c0|decide
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 2) = p ^ 2 → IsMulCommutative (ZMod 2)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  decide

-- TAG: TIER2-zmod2-c0|native_decide
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 2) = p ^ 2 → IsMulCommutative (ZMod 2)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  native_decide

-- TAG: TIER2-zmod2-c0|norm_num
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 2) = p ^ 2 → IsMulCommutative (ZMod 2)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  norm_num

-- TAG: TIER2-zmod2-c0|simp
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 2) = p ^ 2 → IsMulCommutative (ZMod 2)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  simp

-- TAG: TIER2-zmod2-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 2) = p ^ 2 → IsMulCommutative (ZMod 2)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod2-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 2) = p ^ 2 → IsMulCommutative (ZMod 2)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod2-c0|rw [orderOf_zero]; norm_num
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 2) = p ^ 2 → IsMulCommutative (ZMod 2)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod2-c0|tauto
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 2) = p ^ 2 → IsMulCommutative (ZMod 2)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  tauto

-- TAG: TIER2-zmod3-c0|decide
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 3) = p ^ 2 → IsMulCommutative (ZMod 3)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  decide

-- TAG: TIER2-zmod3-c0|native_decide
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 3) = p ^ 2 → IsMulCommutative (ZMod 3)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  native_decide

-- TAG: TIER2-zmod3-c0|norm_num
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 3) = p ^ 2 → IsMulCommutative (ZMod 3)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  norm_num

-- TAG: TIER2-zmod3-c0|simp
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 3) = p ^ 2 → IsMulCommutative (ZMod 3)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  simp

-- TAG: TIER2-zmod3-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 3) = p ^ 2 → IsMulCommutative (ZMod 3)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod3-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 3) = p ^ 2 → IsMulCommutative (ZMod 3)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod3-c0|rw [orderOf_zero]; norm_num
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 3) = p ^ 2 → IsMulCommutative (ZMod 3)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod3-c0|tauto
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 3) = p ^ 2 → IsMulCommutative (ZMod 3)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  tauto

-- TAG: TIER2-zmod3-c1|decide
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 3) = p ^ 2 → IsMulCommutative (ZMod 3)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨3, ?_⟩
  decide

-- TAG: TIER2-zmod3-c1|native_decide
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 3) = p ^ 2 → IsMulCommutative (ZMod 3)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨3, ?_⟩
  native_decide

-- TAG: TIER2-zmod3-c1|norm_num
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 3) = p ^ 2 → IsMulCommutative (ZMod 3)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨3, ?_⟩
  norm_num

-- TAG: TIER2-zmod3-c1|simp
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 3) = p ^ 2 → IsMulCommutative (ZMod 3)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨3, ?_⟩
  simp

-- TAG: TIER2-zmod3-c1|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 3) = p ^ 2 → IsMulCommutative (ZMod 3)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨3, ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod3-c1|rw [Ideal.isPrime_iff]; tauto
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 3) = p ^ 2 → IsMulCommutative (ZMod 3)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨3, ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod3-c1|rw [orderOf_zero]; norm_num
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 3) = p ^ 2 → IsMulCommutative (ZMod 3)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨3, ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod3-c1|tauto
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 3) = p ^ 2 → IsMulCommutative (ZMod 3)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨3, ?_⟩
  tauto

-- TAG: TIER2-zmod4-c0|decide
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 4) = p ^ 2 → IsMulCommutative (ZMod 4)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  decide

-- TAG: TIER2-zmod4-c0|native_decide
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 4) = p ^ 2 → IsMulCommutative (ZMod 4)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  native_decide

-- TAG: TIER2-zmod4-c0|norm_num
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 4) = p ^ 2 → IsMulCommutative (ZMod 4)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  norm_num

-- TAG: TIER2-zmod4-c0|simp
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 4) = p ^ 2 → IsMulCommutative (ZMod 4)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  simp

-- TAG: TIER2-zmod4-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 4) = p ^ 2 → IsMulCommutative (ZMod 4)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod4-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 4) = p ^ 2 → IsMulCommutative (ZMod 4)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod4-c0|rw [orderOf_zero]; norm_num
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 4) = p ^ 2 → IsMulCommutative (ZMod 4)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod4-c0|tauto
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 4) = p ^ 2 → IsMulCommutative (ZMod 4)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  tauto

-- TAG: TIER2-zmod6-c0|decide
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 6) = p ^ 2 → IsMulCommutative (ZMod 6)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  decide

-- TAG: TIER2-zmod6-c0|native_decide
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 6) = p ^ 2 → IsMulCommutative (ZMod 6)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  native_decide

-- TAG: TIER2-zmod6-c0|norm_num
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 6) = p ^ 2 → IsMulCommutative (ZMod 6)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  norm_num

-- TAG: TIER2-zmod6-c0|simp
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 6) = p ^ 2 → IsMulCommutative (ZMod 6)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  simp

-- TAG: TIER2-zmod6-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 6) = p ^ 2 → IsMulCommutative (ZMod 6)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod6-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 6) = p ^ 2 → IsMulCommutative (ZMod 6)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod6-c0|rw [orderOf_zero]; norm_num
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 6) = p ^ 2 → IsMulCommutative (ZMod 6)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod6-c0|tauto
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 6) = p ^ 2 → IsMulCommutative (ZMod 6)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨2, ?_⟩
  tauto

-- TAG: TIER2-zmod6-c1|decide
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 6) = p ^ 2 → IsMulCommutative (ZMod 6)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨3, ?_⟩
  decide

-- TAG: TIER2-zmod6-c1|native_decide
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 6) = p ^ 2 → IsMulCommutative (ZMod 6)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨3, ?_⟩
  native_decide

-- TAG: TIER2-zmod6-c1|norm_num
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 6) = p ^ 2 → IsMulCommutative (ZMod 6)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨3, ?_⟩
  norm_num

-- TAG: TIER2-zmod6-c1|simp
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 6) = p ^ 2 → IsMulCommutative (ZMod 6)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨3, ?_⟩
  simp

-- TAG: TIER2-zmod6-c1|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 6) = p ^ 2 → IsMulCommutative (ZMod 6)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨3, ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod6-c1|rw [Ideal.isPrime_iff]; tauto
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 6) = p ^ 2 → IsMulCommutative (ZMod 6)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨3, ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod6-c1|rw [orderOf_zero]; norm_num
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 6) = p ^ 2 → IsMulCommutative (ZMod 6)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨3, ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod6-c1|tauto
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 6) = p ^ 2 → IsMulCommutative (ZMod 6)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨3, ?_⟩
  tauto

-- TAG: TIER2-zmod8-c0|decide
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 8) = p ^ 2 → IsMulCommutative (ZMod 8)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  decide

-- TAG: TIER2-zmod8-c0|native_decide
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 8) = p ^ 2 → IsMulCommutative (ZMod 8)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  native_decide

-- TAG: TIER2-zmod8-c0|norm_num
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 8) = p ^ 2 → IsMulCommutative (ZMod 8)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  norm_num

-- TAG: TIER2-zmod8-c0|simp
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 8) = p ^ 2 → IsMulCommutative (ZMod 8)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  simp

-- TAG: TIER2-zmod8-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 8) = p ^ 2 → IsMulCommutative (ZMod 8)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod8-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 8) = p ^ 2 → IsMulCommutative (ZMod 8)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod8-c0|rw [orderOf_zero]; norm_num
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 8) = p ^ 2 → IsMulCommutative (ZMod 8)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod8-c0|tauto
example : ∃ {p : ℕ}, ¬ (Nat.card (ZMod 8) = p ^ 2 → IsMulCommutative (ZMod 8)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  tauto

-- TAG: TIER2-quaternion-c0|decide
example : ∃ {p : ℕ}, ¬ (Nat.card (Quaternion ℚ) = p ^ 2 → IsMulCommutative (Quaternion ℚ)) := by
  refine ⟨(Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  decide

-- TAG: TIER2-quaternion-c0|native_decide
example : ∃ {p : ℕ}, ¬ (Nat.card (Quaternion ℚ) = p ^ 2 → IsMulCommutative (Quaternion ℚ)) := by
  refine ⟨(Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  native_decide

-- TAG: TIER2-quaternion-c0|norm_num
example : ∃ {p : ℕ}, ¬ (Nat.card (Quaternion ℚ) = p ^ 2 → IsMulCommutative (Quaternion ℚ)) := by
  refine ⟨(Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  norm_num

-- TAG: TIER2-quaternion-c0|simp
example : ∃ {p : ℕ}, ¬ (Nat.card (Quaternion ℚ) = p ^ 2 → IsMulCommutative (Quaternion ℚ)) := by
  refine ⟨(Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  simp

-- TAG: TIER2-quaternion-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {p : ℕ}, ¬ (Nat.card (Quaternion ℚ) = p ^ 2 → IsMulCommutative (Quaternion ℚ)) := by
  refine ⟨(Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-quaternion-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ {p : ℕ}, ¬ (Nat.card (Quaternion ℚ) = p ^ 2 → IsMulCommutative (Quaternion ℚ)) := by
  refine ⟨(Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-quaternion-c0|rw [orderOf_zero]; norm_num
example : ∃ {p : ℕ}, ¬ (Nat.card (Quaternion ℚ) = p ^ 2 → IsMulCommutative (Quaternion ℚ)) := by
  refine ⟨(Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-quaternion-c0|tauto
example : ∃ {p : ℕ}, ¬ (Nat.card (Quaternion ℚ) = p ^ 2 → IsMulCommutative (Quaternion ℚ)) := by
  refine ⟨(Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  tauto

-- TAG: TIER2-quaternion-c1|decide
example : ∃ {p : ℕ}, ¬ (Nat.card (Quaternion ℚ) = p ^ 2 → IsMulCommutative (Quaternion ℚ)) := by
  refine ⟨(Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  decide

-- TAG: TIER2-quaternion-c1|native_decide
example : ∃ {p : ℕ}, ¬ (Nat.card (Quaternion ℚ) = p ^ 2 → IsMulCommutative (Quaternion ℚ)) := by
  refine ⟨(Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  native_decide

-- TAG: TIER2-quaternion-c1|norm_num
example : ∃ {p : ℕ}, ¬ (Nat.card (Quaternion ℚ) = p ^ 2 → IsMulCommutative (Quaternion ℚ)) := by
  refine ⟨(Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  norm_num

-- TAG: TIER2-quaternion-c1|simp
example : ∃ {p : ℕ}, ¬ (Nat.card (Quaternion ℚ) = p ^ 2 → IsMulCommutative (Quaternion ℚ)) := by
  refine ⟨(Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  simp

-- TAG: TIER2-quaternion-c1|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {p : ℕ}, ¬ (Nat.card (Quaternion ℚ) = p ^ 2 → IsMulCommutative (Quaternion ℚ)) := by
  refine ⟨(Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-quaternion-c1|rw [Ideal.isPrime_iff]; tauto
example : ∃ {p : ℕ}, ¬ (Nat.card (Quaternion ℚ) = p ^ 2 → IsMulCommutative (Quaternion ℚ)) := by
  refine ⟨(Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-quaternion-c1|rw [orderOf_zero]; norm_num
example : ∃ {p : ℕ}, ¬ (Nat.card (Quaternion ℚ) = p ^ 2 → IsMulCommutative (Quaternion ℚ)) := by
  refine ⟨(Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-quaternion-c1|tauto
example : ∃ {p : ℕ}, ¬ (Nat.card (Quaternion ℚ) = p ^ 2 → IsMulCommutative (Quaternion ℚ)) := by
  refine ⟨(Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  tauto
