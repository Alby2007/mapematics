import Mathlib
open Polynomial
open scoped Quaternion

-- TAG: TIER1-EXACT
example : ∀ {M : Type u_4} {N : Type u_5} [inst : DivisionMonoid M] [inst_1 : Group N],
  IsCyclic (M × N) ↔ IsCyclic M ∧ IsCyclic N ∧ (Nat.card M).Coprime (Nat.card N) := by
  exact?

-- TAG: TIER1-AESOP
example : ∀ {M : Type u_4} {N : Type u_5} [inst : DivisionMonoid M] [inst_1 : Group N],
  IsCyclic (M × N) ↔ IsCyclic M ∧ IsCyclic N ∧ (Nat.card M).Coprime (Nat.card N) := by
  aesop

-- TAG: TIER2-zmod2-c0|decide
example : ¬ (IsCyclic ((ZMod 2) × N) ↔ IsCyclic (ZMod 2) ∧ IsCyclic N ∧ (Nat.card (ZMod 2)).Coprime (Nat.card N)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  decide

-- TAG: TIER2-zmod2-c0|native_decide
example : ¬ (IsCyclic ((ZMod 2) × N) ↔ IsCyclic (ZMod 2) ∧ IsCyclic N ∧ (Nat.card (ZMod 2)).Coprime (Nat.card N)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  native_decide

-- TAG: TIER2-zmod2-c0|norm_num
example : ¬ (IsCyclic ((ZMod 2) × N) ↔ IsCyclic (ZMod 2) ∧ IsCyclic N ∧ (Nat.card (ZMod 2)).Coprime (Nat.card N)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  norm_num

-- TAG: TIER2-zmod2-c0|simp
example : ¬ (IsCyclic ((ZMod 2) × N) ↔ IsCyclic (ZMod 2) ∧ IsCyclic N ∧ (Nat.card (ZMod 2)).Coprime (Nat.card N)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  simp

-- TAG: TIER2-zmod2-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ¬ (IsCyclic ((ZMod 2) × N) ↔ IsCyclic (ZMod 2) ∧ IsCyclic N ∧ (Nat.card (ZMod 2)).Coprime (Nat.card N)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod2-c0|rw [Ideal.isPrime_iff]; tauto
example : ¬ (IsCyclic ((ZMod 2) × N) ↔ IsCyclic (ZMod 2) ∧ IsCyclic N ∧ (Nat.card (ZMod 2)).Coprime (Nat.card N)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod2-c0|rw [orderOf_zero]; norm_num
example : ¬ (IsCyclic ((ZMod 2) × N) ↔ IsCyclic (ZMod 2) ∧ IsCyclic N ∧ (Nat.card (ZMod 2)).Coprime (Nat.card N)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod2-c0|tauto
example : ¬ (IsCyclic ((ZMod 2) × N) ↔ IsCyclic (ZMod 2) ∧ IsCyclic N ∧ (Nat.card (ZMod 2)).Coprime (Nat.card N)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  tauto

-- TAG: TIER2-zmod3-c0|decide
example : ¬ (IsCyclic ((ZMod 3) × N) ↔ IsCyclic (ZMod 3) ∧ IsCyclic N ∧ (Nat.card (ZMod 3)).Coprime (Nat.card N)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  decide

-- TAG: TIER2-zmod3-c0|native_decide
example : ¬ (IsCyclic ((ZMod 3) × N) ↔ IsCyclic (ZMod 3) ∧ IsCyclic N ∧ (Nat.card (ZMod 3)).Coprime (Nat.card N)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  native_decide

-- TAG: TIER2-zmod3-c0|norm_num
example : ¬ (IsCyclic ((ZMod 3) × N) ↔ IsCyclic (ZMod 3) ∧ IsCyclic N ∧ (Nat.card (ZMod 3)).Coprime (Nat.card N)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  norm_num

-- TAG: TIER2-zmod3-c0|simp
example : ¬ (IsCyclic ((ZMod 3) × N) ↔ IsCyclic (ZMod 3) ∧ IsCyclic N ∧ (Nat.card (ZMod 3)).Coprime (Nat.card N)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  simp

-- TAG: TIER2-zmod3-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ¬ (IsCyclic ((ZMod 3) × N) ↔ IsCyclic (ZMod 3) ∧ IsCyclic N ∧ (Nat.card (ZMod 3)).Coprime (Nat.card N)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod3-c0|rw [Ideal.isPrime_iff]; tauto
example : ¬ (IsCyclic ((ZMod 3) × N) ↔ IsCyclic (ZMod 3) ∧ IsCyclic N ∧ (Nat.card (ZMod 3)).Coprime (Nat.card N)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod3-c0|rw [orderOf_zero]; norm_num
example : ¬ (IsCyclic ((ZMod 3) × N) ↔ IsCyclic (ZMod 3) ∧ IsCyclic N ∧ (Nat.card (ZMod 3)).Coprime (Nat.card N)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod3-c0|tauto
example : ¬ (IsCyclic ((ZMod 3) × N) ↔ IsCyclic (ZMod 3) ∧ IsCyclic N ∧ (Nat.card (ZMod 3)).Coprime (Nat.card N)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  tauto

-- TAG: TIER2-zmod4-c0|decide
example : ¬ (IsCyclic ((ZMod 4) × N) ↔ IsCyclic (ZMod 4) ∧ IsCyclic N ∧ (Nat.card (ZMod 4)).Coprime (Nat.card N)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  decide

-- TAG: TIER2-zmod4-c0|native_decide
example : ¬ (IsCyclic ((ZMod 4) × N) ↔ IsCyclic (ZMod 4) ∧ IsCyclic N ∧ (Nat.card (ZMod 4)).Coprime (Nat.card N)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  native_decide

-- TAG: TIER2-zmod4-c0|norm_num
example : ¬ (IsCyclic ((ZMod 4) × N) ↔ IsCyclic (ZMod 4) ∧ IsCyclic N ∧ (Nat.card (ZMod 4)).Coprime (Nat.card N)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  norm_num

-- TAG: TIER2-zmod4-c0|simp
example : ¬ (IsCyclic ((ZMod 4) × N) ↔ IsCyclic (ZMod 4) ∧ IsCyclic N ∧ (Nat.card (ZMod 4)).Coprime (Nat.card N)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  simp

-- TAG: TIER2-zmod4-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ¬ (IsCyclic ((ZMod 4) × N) ↔ IsCyclic (ZMod 4) ∧ IsCyclic N ∧ (Nat.card (ZMod 4)).Coprime (Nat.card N)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod4-c0|rw [Ideal.isPrime_iff]; tauto
example : ¬ (IsCyclic ((ZMod 4) × N) ↔ IsCyclic (ZMod 4) ∧ IsCyclic N ∧ (Nat.card (ZMod 4)).Coprime (Nat.card N)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod4-c0|rw [orderOf_zero]; norm_num
example : ¬ (IsCyclic ((ZMod 4) × N) ↔ IsCyclic (ZMod 4) ∧ IsCyclic N ∧ (Nat.card (ZMod 4)).Coprime (Nat.card N)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod4-c0|tauto
example : ¬ (IsCyclic ((ZMod 4) × N) ↔ IsCyclic (ZMod 4) ∧ IsCyclic N ∧ (Nat.card (ZMod 4)).Coprime (Nat.card N)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  tauto

-- TAG: TIER2-zmod6-c0|decide
example : ¬ (IsCyclic ((ZMod 6) × N) ↔ IsCyclic (ZMod 6) ∧ IsCyclic N ∧ (Nat.card (ZMod 6)).Coprime (Nat.card N)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  decide

-- TAG: TIER2-zmod6-c0|native_decide
example : ¬ (IsCyclic ((ZMod 6) × N) ↔ IsCyclic (ZMod 6) ∧ IsCyclic N ∧ (Nat.card (ZMod 6)).Coprime (Nat.card N)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  native_decide

-- TAG: TIER2-zmod6-c0|norm_num
example : ¬ (IsCyclic ((ZMod 6) × N) ↔ IsCyclic (ZMod 6) ∧ IsCyclic N ∧ (Nat.card (ZMod 6)).Coprime (Nat.card N)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  norm_num

-- TAG: TIER2-zmod6-c0|simp
example : ¬ (IsCyclic ((ZMod 6) × N) ↔ IsCyclic (ZMod 6) ∧ IsCyclic N ∧ (Nat.card (ZMod 6)).Coprime (Nat.card N)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  simp

-- TAG: TIER2-zmod6-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ¬ (IsCyclic ((ZMod 6) × N) ↔ IsCyclic (ZMod 6) ∧ IsCyclic N ∧ (Nat.card (ZMod 6)).Coprime (Nat.card N)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod6-c0|rw [Ideal.isPrime_iff]; tauto
example : ¬ (IsCyclic ((ZMod 6) × N) ↔ IsCyclic (ZMod 6) ∧ IsCyclic N ∧ (Nat.card (ZMod 6)).Coprime (Nat.card N)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod6-c0|rw [orderOf_zero]; norm_num
example : ¬ (IsCyclic ((ZMod 6) × N) ↔ IsCyclic (ZMod 6) ∧ IsCyclic N ∧ (Nat.card (ZMod 6)).Coprime (Nat.card N)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod6-c0|tauto
example : ¬ (IsCyclic ((ZMod 6) × N) ↔ IsCyclic (ZMod 6) ∧ IsCyclic N ∧ (Nat.card (ZMod 6)).Coprime (Nat.card N)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  tauto

-- TAG: TIER2-zmod8-c0|decide
example : ¬ (IsCyclic ((ZMod 8) × N) ↔ IsCyclic (ZMod 8) ∧ IsCyclic N ∧ (Nat.card (ZMod 8)).Coprime (Nat.card N)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  decide

-- TAG: TIER2-zmod8-c0|native_decide
example : ¬ (IsCyclic ((ZMod 8) × N) ↔ IsCyclic (ZMod 8) ∧ IsCyclic N ∧ (Nat.card (ZMod 8)).Coprime (Nat.card N)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  native_decide

-- TAG: TIER2-zmod8-c0|norm_num
example : ¬ (IsCyclic ((ZMod 8) × N) ↔ IsCyclic (ZMod 8) ∧ IsCyclic N ∧ (Nat.card (ZMod 8)).Coprime (Nat.card N)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  norm_num

-- TAG: TIER2-zmod8-c0|simp
example : ¬ (IsCyclic ((ZMod 8) × N) ↔ IsCyclic (ZMod 8) ∧ IsCyclic N ∧ (Nat.card (ZMod 8)).Coprime (Nat.card N)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  simp

-- TAG: TIER2-zmod8-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ¬ (IsCyclic ((ZMod 8) × N) ↔ IsCyclic (ZMod 8) ∧ IsCyclic N ∧ (Nat.card (ZMod 8)).Coprime (Nat.card N)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod8-c0|rw [Ideal.isPrime_iff]; tauto
example : ¬ (IsCyclic ((ZMod 8) × N) ↔ IsCyclic (ZMod 8) ∧ IsCyclic N ∧ (Nat.card (ZMod 8)).Coprime (Nat.card N)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod8-c0|rw [orderOf_zero]; norm_num
example : ¬ (IsCyclic ((ZMod 8) × N) ↔ IsCyclic (ZMod 8) ∧ IsCyclic N ∧ (Nat.card (ZMod 8)).Coprime (Nat.card N)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod8-c0|tauto
example : ¬ (IsCyclic ((ZMod 8) × N) ↔ IsCyclic (ZMod 8) ∧ IsCyclic N ∧ (Nat.card (ZMod 8)).Coprime (Nat.card N)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  tauto

-- TAG: TIER2-zmod2xzmod2-c0|decide
example : ¬ (IsCyclic ((ZMod 2 × ZMod 2) × N) ↔ IsCyclic (ZMod 2 × ZMod 2) ∧ IsCyclic N ∧ (Nat.card (ZMod 2 × ZMod 2)).Coprime (Nat.card N)) := by
  decide

-- TAG: TIER2-zmod2xzmod2-c0|native_decide
example : ¬ (IsCyclic ((ZMod 2 × ZMod 2) × N) ↔ IsCyclic (ZMod 2 × ZMod 2) ∧ IsCyclic N ∧ (Nat.card (ZMod 2 × ZMod 2)).Coprime (Nat.card N)) := by
  native_decide

-- TAG: TIER2-zmod2xzmod2-c0|norm_num
example : ¬ (IsCyclic ((ZMod 2 × ZMod 2) × N) ↔ IsCyclic (ZMod 2 × ZMod 2) ∧ IsCyclic N ∧ (Nat.card (ZMod 2 × ZMod 2)).Coprime (Nat.card N)) := by
  norm_num

-- TAG: TIER2-zmod2xzmod2-c0|simp
example : ¬ (IsCyclic ((ZMod 2 × ZMod 2) × N) ↔ IsCyclic (ZMod 2 × ZMod 2) ∧ IsCyclic N ∧ (Nat.card (ZMod 2 × ZMod 2)).Coprime (Nat.card N)) := by
  simp

-- TAG: TIER2-zmod2xzmod2-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ¬ (IsCyclic ((ZMod 2 × ZMod 2) × N) ↔ IsCyclic (ZMod 2 × ZMod 2) ∧ IsCyclic N ∧ (Nat.card (ZMod 2 × ZMod 2)).Coprime (Nat.card N)) := by
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod2xzmod2-c0|rw [Ideal.isPrime_iff]; tauto
example : ¬ (IsCyclic ((ZMod 2 × ZMod 2) × N) ↔ IsCyclic (ZMod 2 × ZMod 2) ∧ IsCyclic N ∧ (Nat.card (ZMod 2 × ZMod 2)).Coprime (Nat.card N)) := by
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod2xzmod2-c0|rw [orderOf_zero]; norm_num
example : ¬ (IsCyclic ((ZMod 2 × ZMod 2) × N) ↔ IsCyclic (ZMod 2 × ZMod 2) ∧ IsCyclic N ∧ (Nat.card (ZMod 2 × ZMod 2)).Coprime (Nat.card N)) := by
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod2xzmod2-c0|tauto
example : ¬ (IsCyclic ((ZMod 2 × ZMod 2) × N) ↔ IsCyclic (ZMod 2 × ZMod 2) ∧ IsCyclic N ∧ (Nat.card (ZMod 2 × ZMod 2)).Coprime (Nat.card N)) := by
  tauto

-- TAG: TIER2-multnat-c0|decide
example : ¬ (IsCyclic ((Multiplicative ℕ) × N) ↔ IsCyclic (Multiplicative ℕ) ∧ IsCyclic N ∧ (Nat.card (Multiplicative ℕ)).Coprime (Nat.card N)) := by
  decide

-- TAG: TIER2-multnat-c0|native_decide
example : ¬ (IsCyclic ((Multiplicative ℕ) × N) ↔ IsCyclic (Multiplicative ℕ) ∧ IsCyclic N ∧ (Nat.card (Multiplicative ℕ)).Coprime (Nat.card N)) := by
  native_decide

-- TAG: TIER2-multnat-c0|norm_num
example : ¬ (IsCyclic ((Multiplicative ℕ) × N) ↔ IsCyclic (Multiplicative ℕ) ∧ IsCyclic N ∧ (Nat.card (Multiplicative ℕ)).Coprime (Nat.card N)) := by
  norm_num

-- TAG: TIER2-multnat-c0|simp
example : ¬ (IsCyclic ((Multiplicative ℕ) × N) ↔ IsCyclic (Multiplicative ℕ) ∧ IsCyclic N ∧ (Nat.card (Multiplicative ℕ)).Coprime (Nat.card N)) := by
  simp

-- TAG: TIER2-multnat-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ¬ (IsCyclic ((Multiplicative ℕ) × N) ↔ IsCyclic (Multiplicative ℕ) ∧ IsCyclic N ∧ (Nat.card (Multiplicative ℕ)).Coprime (Nat.card N)) := by
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-multnat-c0|rw [Ideal.isPrime_iff]; tauto
example : ¬ (IsCyclic ((Multiplicative ℕ) × N) ↔ IsCyclic (Multiplicative ℕ) ∧ IsCyclic N ∧ (Nat.card (Multiplicative ℕ)).Coprime (Nat.card N)) := by
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-multnat-c0|rw [orderOf_zero]; norm_num
example : ¬ (IsCyclic ((Multiplicative ℕ) × N) ↔ IsCyclic (Multiplicative ℕ) ∧ IsCyclic N ∧ (Nat.card (Multiplicative ℕ)).Coprime (Nat.card N)) := by
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-multnat-c0|tauto
example : ¬ (IsCyclic ((Multiplicative ℕ) × N) ↔ IsCyclic (Multiplicative ℕ) ∧ IsCyclic N ∧ (Nat.card (Multiplicative ℕ)).Coprime (Nat.card N)) := by
  tauto

-- TAG: TIER2-multint-c0|decide
example : ¬ (IsCyclic ((Multiplicative ℤ) × N) ↔ IsCyclic (Multiplicative ℤ) ∧ IsCyclic N ∧ (Nat.card (Multiplicative ℤ)).Coprime (Nat.card N)) := by
  decide

-- TAG: TIER2-multint-c0|native_decide
example : ¬ (IsCyclic ((Multiplicative ℤ) × N) ↔ IsCyclic (Multiplicative ℤ) ∧ IsCyclic N ∧ (Nat.card (Multiplicative ℤ)).Coprime (Nat.card N)) := by
  native_decide

-- TAG: TIER2-multint-c0|norm_num
example : ¬ (IsCyclic ((Multiplicative ℤ) × N) ↔ IsCyclic (Multiplicative ℤ) ∧ IsCyclic N ∧ (Nat.card (Multiplicative ℤ)).Coprime (Nat.card N)) := by
  norm_num

-- TAG: TIER2-multint-c0|simp
example : ¬ (IsCyclic ((Multiplicative ℤ) × N) ↔ IsCyclic (Multiplicative ℤ) ∧ IsCyclic N ∧ (Nat.card (Multiplicative ℤ)).Coprime (Nat.card N)) := by
  simp

-- TAG: TIER2-multint-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ¬ (IsCyclic ((Multiplicative ℤ) × N) ↔ IsCyclic (Multiplicative ℤ) ∧ IsCyclic N ∧ (Nat.card (Multiplicative ℤ)).Coprime (Nat.card N)) := by
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-multint-c0|rw [Ideal.isPrime_iff]; tauto
example : ¬ (IsCyclic ((Multiplicative ℤ) × N) ↔ IsCyclic (Multiplicative ℤ) ∧ IsCyclic N ∧ (Nat.card (Multiplicative ℤ)).Coprime (Nat.card N)) := by
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-multint-c0|rw [orderOf_zero]; norm_num
example : ¬ (IsCyclic ((Multiplicative ℤ) × N) ↔ IsCyclic (Multiplicative ℤ) ∧ IsCyclic N ∧ (Nat.card (Multiplicative ℤ)).Coprime (Nat.card N)) := by
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-multint-c0|tauto
example : ¬ (IsCyclic ((Multiplicative ℤ) × N) ↔ IsCyclic (Multiplicative ℤ) ∧ IsCyclic N ∧ (Nat.card (Multiplicative ℤ)).Coprime (Nat.card N)) := by
  tauto

-- TAG: TIER2-s3-c0|decide
example : ¬ (IsCyclic ((Equiv.Perm (Fin 3)) × N) ↔ IsCyclic (Equiv.Perm (Fin 3)) ∧ IsCyclic N ∧ (Nat.card (Equiv.Perm (Fin 3))).Coprime (Nat.card N)) := by
  decide

-- TAG: TIER2-s3-c0|native_decide
example : ¬ (IsCyclic ((Equiv.Perm (Fin 3)) × N) ↔ IsCyclic (Equiv.Perm (Fin 3)) ∧ IsCyclic N ∧ (Nat.card (Equiv.Perm (Fin 3))).Coprime (Nat.card N)) := by
  native_decide

-- TAG: TIER2-s3-c0|norm_num
example : ¬ (IsCyclic ((Equiv.Perm (Fin 3)) × N) ↔ IsCyclic (Equiv.Perm (Fin 3)) ∧ IsCyclic N ∧ (Nat.card (Equiv.Perm (Fin 3))).Coprime (Nat.card N)) := by
  norm_num

-- TAG: TIER2-s3-c0|simp
example : ¬ (IsCyclic ((Equiv.Perm (Fin 3)) × N) ↔ IsCyclic (Equiv.Perm (Fin 3)) ∧ IsCyclic N ∧ (Nat.card (Equiv.Perm (Fin 3))).Coprime (Nat.card N)) := by
  simp

-- TAG: TIER2-s3-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ¬ (IsCyclic ((Equiv.Perm (Fin 3)) × N) ↔ IsCyclic (Equiv.Perm (Fin 3)) ∧ IsCyclic N ∧ (Nat.card (Equiv.Perm (Fin 3))).Coprime (Nat.card N)) := by
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-s3-c0|rw [Ideal.isPrime_iff]; tauto
example : ¬ (IsCyclic ((Equiv.Perm (Fin 3)) × N) ↔ IsCyclic (Equiv.Perm (Fin 3)) ∧ IsCyclic N ∧ (Nat.card (Equiv.Perm (Fin 3))).Coprime (Nat.card N)) := by
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-s3-c0|rw [orderOf_zero]; norm_num
example : ¬ (IsCyclic ((Equiv.Perm (Fin 3)) × N) ↔ IsCyclic (Equiv.Perm (Fin 3)) ∧ IsCyclic N ∧ (Nat.card (Equiv.Perm (Fin 3))).Coprime (Nat.card N)) := by
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-s3-c0|tauto
example : ¬ (IsCyclic ((Equiv.Perm (Fin 3)) × N) ↔ IsCyclic (Equiv.Perm (Fin 3)) ∧ IsCyclic N ∧ (Nat.card (Equiv.Perm (Fin 3))).Coprime (Nat.card N)) := by
  tauto

-- TAG: TIER2-matzmod2-c0|decide
example : ¬ (IsCyclic ((Matrix (Fin 2) (Fin 2) (ZMod 2)) × N) ↔ IsCyclic (Matrix (Fin 2) (Fin 2) (ZMod 2)) ∧ IsCyclic N ∧ (Nat.card (Matrix (Fin 2) (Fin 2) (ZMod 2))).Coprime (Nat.card N)) := by
  decide

-- TAG: TIER2-matzmod2-c0|native_decide
example : ¬ (IsCyclic ((Matrix (Fin 2) (Fin 2) (ZMod 2)) × N) ↔ IsCyclic (Matrix (Fin 2) (Fin 2) (ZMod 2)) ∧ IsCyclic N ∧ (Nat.card (Matrix (Fin 2) (Fin 2) (ZMod 2))).Coprime (Nat.card N)) := by
  native_decide

-- TAG: TIER2-matzmod2-c0|norm_num
example : ¬ (IsCyclic ((Matrix (Fin 2) (Fin 2) (ZMod 2)) × N) ↔ IsCyclic (Matrix (Fin 2) (Fin 2) (ZMod 2)) ∧ IsCyclic N ∧ (Nat.card (Matrix (Fin 2) (Fin 2) (ZMod 2))).Coprime (Nat.card N)) := by
  norm_num

-- TAG: TIER2-matzmod2-c0|simp
example : ¬ (IsCyclic ((Matrix (Fin 2) (Fin 2) (ZMod 2)) × N) ↔ IsCyclic (Matrix (Fin 2) (Fin 2) (ZMod 2)) ∧ IsCyclic N ∧ (Nat.card (Matrix (Fin 2) (Fin 2) (ZMod 2))).Coprime (Nat.card N)) := by
  simp

-- TAG: TIER2-matzmod2-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ¬ (IsCyclic ((Matrix (Fin 2) (Fin 2) (ZMod 2)) × N) ↔ IsCyclic (Matrix (Fin 2) (Fin 2) (ZMod 2)) ∧ IsCyclic N ∧ (Nat.card (Matrix (Fin 2) (Fin 2) (ZMod 2))).Coprime (Nat.card N)) := by
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-matzmod2-c0|rw [Ideal.isPrime_iff]; tauto
example : ¬ (IsCyclic ((Matrix (Fin 2) (Fin 2) (ZMod 2)) × N) ↔ IsCyclic (Matrix (Fin 2) (Fin 2) (ZMod 2)) ∧ IsCyclic N ∧ (Nat.card (Matrix (Fin 2) (Fin 2) (ZMod 2))).Coprime (Nat.card N)) := by
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-matzmod2-c0|rw [orderOf_zero]; norm_num
example : ¬ (IsCyclic ((Matrix (Fin 2) (Fin 2) (ZMod 2)) × N) ↔ IsCyclic (Matrix (Fin 2) (Fin 2) (ZMod 2)) ∧ IsCyclic N ∧ (Nat.card (Matrix (Fin 2) (Fin 2) (ZMod 2))).Coprime (Nat.card N)) := by
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-matzmod2-c0|tauto
example : ¬ (IsCyclic ((Matrix (Fin 2) (Fin 2) (ZMod 2)) × N) ↔ IsCyclic (Matrix (Fin 2) (Fin 2) (ZMod 2)) ∧ IsCyclic N ∧ (Nat.card (Matrix (Fin 2) (Fin 2) (ZMod 2))).Coprime (Nat.card N)) := by
  tauto

-- TAG: TIER2-uppertri-c0|decide
example : ¬ (IsCyclic (({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0}) × N) ↔ IsCyclic ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0}) ∧ IsCyclic N ∧ (Nat.card ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0})).Coprime (Nat.card N)) := by
  decide

-- TAG: TIER2-uppertri-c0|native_decide
example : ¬ (IsCyclic (({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0}) × N) ↔ IsCyclic ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0}) ∧ IsCyclic N ∧ (Nat.card ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0})).Coprime (Nat.card N)) := by
  native_decide

-- TAG: TIER2-uppertri-c0|norm_num
example : ¬ (IsCyclic (({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0}) × N) ↔ IsCyclic ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0}) ∧ IsCyclic N ∧ (Nat.card ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0})).Coprime (Nat.card N)) := by
  norm_num

-- TAG: TIER2-uppertri-c0|simp
example : ¬ (IsCyclic (({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0}) × N) ↔ IsCyclic ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0}) ∧ IsCyclic N ∧ (Nat.card ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0})).Coprime (Nat.card N)) := by
  simp

-- TAG: TIER2-uppertri-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ¬ (IsCyclic (({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0}) × N) ↔ IsCyclic ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0}) ∧ IsCyclic N ∧ (Nat.card ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0})).Coprime (Nat.card N)) := by
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-uppertri-c0|rw [Ideal.isPrime_iff]; tauto
example : ¬ (IsCyclic (({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0}) × N) ↔ IsCyclic ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0}) ∧ IsCyclic N ∧ (Nat.card ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0})).Coprime (Nat.card N)) := by
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-uppertri-c0|rw [orderOf_zero]; norm_num
example : ¬ (IsCyclic (({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0}) × N) ↔ IsCyclic ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0}) ∧ IsCyclic N ∧ (Nat.card ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0})).Coprime (Nat.card N)) := by
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-uppertri-c0|tauto
example : ¬ (IsCyclic (({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0}) × N) ↔ IsCyclic ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0}) ∧ IsCyclic N ∧ (Nat.card ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0})).Coprime (Nat.card N)) := by
  tauto

-- TAG: TIER2-quaternion-c0|decide
example : ¬ (IsCyclic ((Quaternion ℚ) × N) ↔ IsCyclic (Quaternion ℚ) ∧ IsCyclic N ∧ (Nat.card (Quaternion ℚ)).Coprime (Nat.card N)) := by
  decide

-- TAG: TIER2-quaternion-c0|native_decide
example : ¬ (IsCyclic ((Quaternion ℚ) × N) ↔ IsCyclic (Quaternion ℚ) ∧ IsCyclic N ∧ (Nat.card (Quaternion ℚ)).Coprime (Nat.card N)) := by
  native_decide

-- TAG: TIER2-quaternion-c0|norm_num
example : ¬ (IsCyclic ((Quaternion ℚ) × N) ↔ IsCyclic (Quaternion ℚ) ∧ IsCyclic N ∧ (Nat.card (Quaternion ℚ)).Coprime (Nat.card N)) := by
  norm_num

-- TAG: TIER2-quaternion-c0|simp
example : ¬ (IsCyclic ((Quaternion ℚ) × N) ↔ IsCyclic (Quaternion ℚ) ∧ IsCyclic N ∧ (Nat.card (Quaternion ℚ)).Coprime (Nat.card N)) := by
  simp

-- TAG: TIER2-quaternion-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ¬ (IsCyclic ((Quaternion ℚ) × N) ↔ IsCyclic (Quaternion ℚ) ∧ IsCyclic N ∧ (Nat.card (Quaternion ℚ)).Coprime (Nat.card N)) := by
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-quaternion-c0|rw [Ideal.isPrime_iff]; tauto
example : ¬ (IsCyclic ((Quaternion ℚ) × N) ↔ IsCyclic (Quaternion ℚ) ∧ IsCyclic N ∧ (Nat.card (Quaternion ℚ)).Coprime (Nat.card N)) := by
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-quaternion-c0|rw [orderOf_zero]; norm_num
example : ¬ (IsCyclic ((Quaternion ℚ) × N) ↔ IsCyclic (Quaternion ℚ) ∧ IsCyclic N ∧ (Nat.card (Quaternion ℚ)).Coprime (Nat.card N)) := by
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-quaternion-c0|tauto
example : ¬ (IsCyclic ((Quaternion ℚ) × N) ↔ IsCyclic (Quaternion ℚ) ∧ IsCyclic N ∧ (Nat.card (Quaternion ℚ)).Coprime (Nat.card N)) := by
  tauto

-- TAG: TIER2-trivialring-c0|decide
example : ¬ (IsCyclic (PUnit × N) ↔ IsCyclic PUnit ∧ IsCyclic N ∧ (Nat.card PUnit).Coprime (Nat.card N)) := by
  decide

-- TAG: TIER2-trivialring-c0|native_decide
example : ¬ (IsCyclic (PUnit × N) ↔ IsCyclic PUnit ∧ IsCyclic N ∧ (Nat.card PUnit).Coprime (Nat.card N)) := by
  native_decide

-- TAG: TIER2-trivialring-c0|norm_num
example : ¬ (IsCyclic (PUnit × N) ↔ IsCyclic PUnit ∧ IsCyclic N ∧ (Nat.card PUnit).Coprime (Nat.card N)) := by
  norm_num

-- TAG: TIER2-trivialring-c0|simp
example : ¬ (IsCyclic (PUnit × N) ↔ IsCyclic PUnit ∧ IsCyclic N ∧ (Nat.card PUnit).Coprime (Nat.card N)) := by
  simp

-- TAG: TIER2-trivialring-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ¬ (IsCyclic (PUnit × N) ↔ IsCyclic PUnit ∧ IsCyclic N ∧ (Nat.card PUnit).Coprime (Nat.card N)) := by
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-trivialring-c0|rw [Ideal.isPrime_iff]; tauto
example : ¬ (IsCyclic (PUnit × N) ↔ IsCyclic PUnit ∧ IsCyclic N ∧ (Nat.card PUnit).Coprime (Nat.card N)) := by
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-trivialring-c0|rw [orderOf_zero]; norm_num
example : ¬ (IsCyclic (PUnit × N) ↔ IsCyclic PUnit ∧ IsCyclic N ∧ (Nat.card PUnit).Coprime (Nat.card N)) := by
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-trivialring-c0|tauto
example : ¬ (IsCyclic (PUnit × N) ↔ IsCyclic PUnit ∧ IsCyclic N ∧ (Nat.card PUnit).Coprime (Nat.card N)) := by
  tauto

-- TAG: TIER2-natinf-c0|decide
example : ¬ (IsCyclic ((ℕ∞) × N) ↔ IsCyclic (ℕ∞) ∧ IsCyclic N ∧ (Nat.card (ℕ∞)).Coprime (Nat.card N)) := by
  decide

-- TAG: TIER2-natinf-c0|native_decide
example : ¬ (IsCyclic ((ℕ∞) × N) ↔ IsCyclic (ℕ∞) ∧ IsCyclic N ∧ (Nat.card (ℕ∞)).Coprime (Nat.card N)) := by
  native_decide

-- TAG: TIER2-natinf-c0|norm_num
example : ¬ (IsCyclic ((ℕ∞) × N) ↔ IsCyclic (ℕ∞) ∧ IsCyclic N ∧ (Nat.card (ℕ∞)).Coprime (Nat.card N)) := by
  norm_num

-- TAG: TIER2-natinf-c0|simp
example : ¬ (IsCyclic ((ℕ∞) × N) ↔ IsCyclic (ℕ∞) ∧ IsCyclic N ∧ (Nat.card (ℕ∞)).Coprime (Nat.card N)) := by
  simp

-- TAG: TIER2-natinf-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ¬ (IsCyclic ((ℕ∞) × N) ↔ IsCyclic (ℕ∞) ∧ IsCyclic N ∧ (Nat.card (ℕ∞)).Coprime (Nat.card N)) := by
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-natinf-c0|rw [Ideal.isPrime_iff]; tauto
example : ¬ (IsCyclic ((ℕ∞) × N) ↔ IsCyclic (ℕ∞) ∧ IsCyclic N ∧ (Nat.card (ℕ∞)).Coprime (Nat.card N)) := by
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-natinf-c0|rw [orderOf_zero]; norm_num
example : ¬ (IsCyclic ((ℕ∞) × N) ↔ IsCyclic (ℕ∞) ∧ IsCyclic N ∧ (Nat.card (ℕ∞)).Coprime (Nat.card N)) := by
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-natinf-c0|tauto
example : ¬ (IsCyclic ((ℕ∞) × N) ↔ IsCyclic (ℕ∞) ∧ IsCyclic N ∧ (Nat.card (ℕ∞)).Coprime (Nat.card N)) := by
  tauto
