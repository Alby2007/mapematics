import Mathlib
open Polynomial
open scoped Quaternion

-- TAG: TIER1-EXACT
example : ∀ (G : Type u) [inst : DivisionMonoid G] (F : Type v) [inst_1 : Field F] [inst_2 : MulSemiringAction G F] [inst_3 : Fintype G],
  Module.finrank (↥(FixedPoints.subfield G F)) F ≤ Fintype.card G := by
  exact?

-- TAG: TIER1-AESOP
example : ∀ (G : Type u) [inst : DivisionMonoid G] (F : Type v) [inst_1 : Field F] [inst_2 : MulSemiringAction G F] [inst_3 : Fintype G],
  Module.finrank (↥(FixedPoints.subfield G F)) F ≤ Fintype.card G := by
  aesop

-- TAG: TIER2-zmod2-c0|decide
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 2) F)) F ≤ Fintype.card (ZMod 2)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  decide

-- TAG: TIER2-zmod2-c0|native_decide
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 2) F)) F ≤ Fintype.card (ZMod 2)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  native_decide

-- TAG: TIER2-zmod2-c0|norm_num
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 2) F)) F ≤ Fintype.card (ZMod 2)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  norm_num

-- TAG: TIER2-zmod2-c0|simp
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 2) F)) F ≤ Fintype.card (ZMod 2)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  simp

-- TAG: TIER2-zmod2-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 2) F)) F ≤ Fintype.card (ZMod 2)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod2-c0|rw [Ideal.isPrime_iff]; tauto
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 2) F)) F ≤ Fintype.card (ZMod 2)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod2-c0|rw [orderOf_zero]; norm_num
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 2) F)) F ≤ Fintype.card (ZMod 2)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod2-c0|tauto
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 2) F)) F ≤ Fintype.card (ZMod 2)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  tauto

-- TAG: TIER2-zmod3-c0|decide
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 3) F)) F ≤ Fintype.card (ZMod 3)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  decide

-- TAG: TIER2-zmod3-c0|native_decide
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 3) F)) F ≤ Fintype.card (ZMod 3)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  native_decide

-- TAG: TIER2-zmod3-c0|norm_num
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 3) F)) F ≤ Fintype.card (ZMod 3)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  norm_num

-- TAG: TIER2-zmod3-c0|simp
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 3) F)) F ≤ Fintype.card (ZMod 3)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  simp

-- TAG: TIER2-zmod3-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 3) F)) F ≤ Fintype.card (ZMod 3)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod3-c0|rw [Ideal.isPrime_iff]; tauto
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 3) F)) F ≤ Fintype.card (ZMod 3)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod3-c0|rw [orderOf_zero]; norm_num
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 3) F)) F ≤ Fintype.card (ZMod 3)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod3-c0|tauto
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 3) F)) F ≤ Fintype.card (ZMod 3)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  tauto

-- TAG: TIER2-zmod4-c0|decide
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 4) F)) F ≤ Fintype.card (ZMod 4)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  decide

-- TAG: TIER2-zmod4-c0|native_decide
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 4) F)) F ≤ Fintype.card (ZMod 4)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  native_decide

-- TAG: TIER2-zmod4-c0|norm_num
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 4) F)) F ≤ Fintype.card (ZMod 4)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  norm_num

-- TAG: TIER2-zmod4-c0|simp
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 4) F)) F ≤ Fintype.card (ZMod 4)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  simp

-- TAG: TIER2-zmod4-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 4) F)) F ≤ Fintype.card (ZMod 4)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod4-c0|rw [Ideal.isPrime_iff]; tauto
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 4) F)) F ≤ Fintype.card (ZMod 4)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod4-c0|rw [orderOf_zero]; norm_num
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 4) F)) F ≤ Fintype.card (ZMod 4)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod4-c0|tauto
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 4) F)) F ≤ Fintype.card (ZMod 4)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  tauto

-- TAG: TIER2-zmod6-c0|decide
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 6) F)) F ≤ Fintype.card (ZMod 6)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  decide

-- TAG: TIER2-zmod6-c0|native_decide
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 6) F)) F ≤ Fintype.card (ZMod 6)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  native_decide

-- TAG: TIER2-zmod6-c0|norm_num
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 6) F)) F ≤ Fintype.card (ZMod 6)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  norm_num

-- TAG: TIER2-zmod6-c0|simp
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 6) F)) F ≤ Fintype.card (ZMod 6)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  simp

-- TAG: TIER2-zmod6-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 6) F)) F ≤ Fintype.card (ZMod 6)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod6-c0|rw [Ideal.isPrime_iff]; tauto
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 6) F)) F ≤ Fintype.card (ZMod 6)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod6-c0|rw [orderOf_zero]; norm_num
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 6) F)) F ≤ Fintype.card (ZMod 6)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod6-c0|tauto
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 6) F)) F ≤ Fintype.card (ZMod 6)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  tauto

-- TAG: TIER2-zmod8-c0|decide
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 8) F)) F ≤ Fintype.card (ZMod 8)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  decide

-- TAG: TIER2-zmod8-c0|native_decide
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 8) F)) F ≤ Fintype.card (ZMod 8)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  native_decide

-- TAG: TIER2-zmod8-c0|norm_num
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 8) F)) F ≤ Fintype.card (ZMod 8)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  norm_num

-- TAG: TIER2-zmod8-c0|simp
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 8) F)) F ≤ Fintype.card (ZMod 8)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  simp

-- TAG: TIER2-zmod8-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 8) F)) F ≤ Fintype.card (ZMod 8)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod8-c0|rw [Ideal.isPrime_iff]; tauto
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 8) F)) F ≤ Fintype.card (ZMod 8)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod8-c0|rw [orderOf_zero]; norm_num
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 8) F)) F ≤ Fintype.card (ZMod 8)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod8-c0|tauto
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 8) F)) F ≤ Fintype.card (ZMod 8)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  tauto

-- TAG: TIER2-zmod2xzmod2-c0|decide
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 2 × ZMod 2) F)) F ≤ Fintype.card (ZMod 2 × ZMod 2)) := by
  decide

-- TAG: TIER2-zmod2xzmod2-c0|native_decide
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 2 × ZMod 2) F)) F ≤ Fintype.card (ZMod 2 × ZMod 2)) := by
  native_decide

-- TAG: TIER2-zmod2xzmod2-c0|norm_num
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 2 × ZMod 2) F)) F ≤ Fintype.card (ZMod 2 × ZMod 2)) := by
  norm_num

-- TAG: TIER2-zmod2xzmod2-c0|simp
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 2 × ZMod 2) F)) F ≤ Fintype.card (ZMod 2 × ZMod 2)) := by
  simp

-- TAG: TIER2-zmod2xzmod2-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 2 × ZMod 2) F)) F ≤ Fintype.card (ZMod 2 × ZMod 2)) := by
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod2xzmod2-c0|rw [Ideal.isPrime_iff]; tauto
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 2 × ZMod 2) F)) F ≤ Fintype.card (ZMod 2 × ZMod 2)) := by
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod2xzmod2-c0|rw [orderOf_zero]; norm_num
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 2 × ZMod 2) F)) F ≤ Fintype.card (ZMod 2 × ZMod 2)) := by
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod2xzmod2-c0|tauto
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ZMod 2 × ZMod 2) F)) F ≤ Fintype.card (ZMod 2 × ZMod 2)) := by
  tauto

-- TAG: TIER2-multnat-c0|decide
example : ¬ (Module.finrank (↥(FixedPoints.subfield (Multiplicative ℕ) F)) F ≤ Fintype.card (Multiplicative ℕ)) := by
  decide

-- TAG: TIER2-multnat-c0|native_decide
example : ¬ (Module.finrank (↥(FixedPoints.subfield (Multiplicative ℕ) F)) F ≤ Fintype.card (Multiplicative ℕ)) := by
  native_decide

-- TAG: TIER2-multnat-c0|norm_num
example : ¬ (Module.finrank (↥(FixedPoints.subfield (Multiplicative ℕ) F)) F ≤ Fintype.card (Multiplicative ℕ)) := by
  norm_num

-- TAG: TIER2-multnat-c0|simp
example : ¬ (Module.finrank (↥(FixedPoints.subfield (Multiplicative ℕ) F)) F ≤ Fintype.card (Multiplicative ℕ)) := by
  simp

-- TAG: TIER2-multnat-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ¬ (Module.finrank (↥(FixedPoints.subfield (Multiplicative ℕ) F)) F ≤ Fintype.card (Multiplicative ℕ)) := by
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-multnat-c0|rw [Ideal.isPrime_iff]; tauto
example : ¬ (Module.finrank (↥(FixedPoints.subfield (Multiplicative ℕ) F)) F ≤ Fintype.card (Multiplicative ℕ)) := by
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-multnat-c0|rw [orderOf_zero]; norm_num
example : ¬ (Module.finrank (↥(FixedPoints.subfield (Multiplicative ℕ) F)) F ≤ Fintype.card (Multiplicative ℕ)) := by
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-multnat-c0|tauto
example : ¬ (Module.finrank (↥(FixedPoints.subfield (Multiplicative ℕ) F)) F ≤ Fintype.card (Multiplicative ℕ)) := by
  tauto

-- TAG: TIER2-multint-c0|decide
example : ¬ (Module.finrank (↥(FixedPoints.subfield (Multiplicative ℤ) F)) F ≤ Fintype.card (Multiplicative ℤ)) := by
  decide

-- TAG: TIER2-multint-c0|native_decide
example : ¬ (Module.finrank (↥(FixedPoints.subfield (Multiplicative ℤ) F)) F ≤ Fintype.card (Multiplicative ℤ)) := by
  native_decide

-- TAG: TIER2-multint-c0|norm_num
example : ¬ (Module.finrank (↥(FixedPoints.subfield (Multiplicative ℤ) F)) F ≤ Fintype.card (Multiplicative ℤ)) := by
  norm_num

-- TAG: TIER2-multint-c0|simp
example : ¬ (Module.finrank (↥(FixedPoints.subfield (Multiplicative ℤ) F)) F ≤ Fintype.card (Multiplicative ℤ)) := by
  simp

-- TAG: TIER2-multint-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ¬ (Module.finrank (↥(FixedPoints.subfield (Multiplicative ℤ) F)) F ≤ Fintype.card (Multiplicative ℤ)) := by
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-multint-c0|rw [Ideal.isPrime_iff]; tauto
example : ¬ (Module.finrank (↥(FixedPoints.subfield (Multiplicative ℤ) F)) F ≤ Fintype.card (Multiplicative ℤ)) := by
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-multint-c0|rw [orderOf_zero]; norm_num
example : ¬ (Module.finrank (↥(FixedPoints.subfield (Multiplicative ℤ) F)) F ≤ Fintype.card (Multiplicative ℤ)) := by
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-multint-c0|tauto
example : ¬ (Module.finrank (↥(FixedPoints.subfield (Multiplicative ℤ) F)) F ≤ Fintype.card (Multiplicative ℤ)) := by
  tauto

-- TAG: TIER2-s3-c0|decide
example : ¬ (Module.finrank (↥(FixedPoints.subfield (Equiv.Perm (Fin 3)) F)) F ≤ Fintype.card (Equiv.Perm (Fin 3))) := by
  decide

-- TAG: TIER2-s3-c0|native_decide
example : ¬ (Module.finrank (↥(FixedPoints.subfield (Equiv.Perm (Fin 3)) F)) F ≤ Fintype.card (Equiv.Perm (Fin 3))) := by
  native_decide

-- TAG: TIER2-s3-c0|norm_num
example : ¬ (Module.finrank (↥(FixedPoints.subfield (Equiv.Perm (Fin 3)) F)) F ≤ Fintype.card (Equiv.Perm (Fin 3))) := by
  norm_num

-- TAG: TIER2-s3-c0|simp
example : ¬ (Module.finrank (↥(FixedPoints.subfield (Equiv.Perm (Fin 3)) F)) F ≤ Fintype.card (Equiv.Perm (Fin 3))) := by
  simp

-- TAG: TIER2-s3-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ¬ (Module.finrank (↥(FixedPoints.subfield (Equiv.Perm (Fin 3)) F)) F ≤ Fintype.card (Equiv.Perm (Fin 3))) := by
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-s3-c0|rw [Ideal.isPrime_iff]; tauto
example : ¬ (Module.finrank (↥(FixedPoints.subfield (Equiv.Perm (Fin 3)) F)) F ≤ Fintype.card (Equiv.Perm (Fin 3))) := by
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-s3-c0|rw [orderOf_zero]; norm_num
example : ¬ (Module.finrank (↥(FixedPoints.subfield (Equiv.Perm (Fin 3)) F)) F ≤ Fintype.card (Equiv.Perm (Fin 3))) := by
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-s3-c0|tauto
example : ¬ (Module.finrank (↥(FixedPoints.subfield (Equiv.Perm (Fin 3)) F)) F ≤ Fintype.card (Equiv.Perm (Fin 3))) := by
  tauto

-- TAG: TIER2-matzmod2-c0|decide
example : ¬ (Module.finrank (↥(FixedPoints.subfield (Matrix (Fin 2) (Fin 2) (ZMod 2)) F)) F ≤ Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
  decide

-- TAG: TIER2-matzmod2-c0|native_decide
example : ¬ (Module.finrank (↥(FixedPoints.subfield (Matrix (Fin 2) (Fin 2) (ZMod 2)) F)) F ≤ Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
  native_decide

-- TAG: TIER2-matzmod2-c0|norm_num
example : ¬ (Module.finrank (↥(FixedPoints.subfield (Matrix (Fin 2) (Fin 2) (ZMod 2)) F)) F ≤ Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
  norm_num

-- TAG: TIER2-matzmod2-c0|simp
example : ¬ (Module.finrank (↥(FixedPoints.subfield (Matrix (Fin 2) (Fin 2) (ZMod 2)) F)) F ≤ Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
  simp

-- TAG: TIER2-matzmod2-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ¬ (Module.finrank (↥(FixedPoints.subfield (Matrix (Fin 2) (Fin 2) (ZMod 2)) F)) F ≤ Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-matzmod2-c0|rw [Ideal.isPrime_iff]; tauto
example : ¬ (Module.finrank (↥(FixedPoints.subfield (Matrix (Fin 2) (Fin 2) (ZMod 2)) F)) F ≤ Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-matzmod2-c0|rw [orderOf_zero]; norm_num
example : ¬ (Module.finrank (↥(FixedPoints.subfield (Matrix (Fin 2) (Fin 2) (ZMod 2)) F)) F ≤ Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-matzmod2-c0|tauto
example : ¬ (Module.finrank (↥(FixedPoints.subfield (Matrix (Fin 2) (Fin 2) (ZMod 2)) F)) F ≤ Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
  tauto

-- TAG: TIER2-uppertri-c0|decide
example : ¬ (Module.finrank (↥(FixedPoints.subfield ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0}) F)) F ≤ Fintype.card ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0})) := by
  decide

-- TAG: TIER2-uppertri-c0|native_decide
example : ¬ (Module.finrank (↥(FixedPoints.subfield ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0}) F)) F ≤ Fintype.card ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0})) := by
  native_decide

-- TAG: TIER2-uppertri-c0|norm_num
example : ¬ (Module.finrank (↥(FixedPoints.subfield ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0}) F)) F ≤ Fintype.card ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0})) := by
  norm_num

-- TAG: TIER2-uppertri-c0|simp
example : ¬ (Module.finrank (↥(FixedPoints.subfield ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0}) F)) F ≤ Fintype.card ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0})) := by
  simp

-- TAG: TIER2-uppertri-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ¬ (Module.finrank (↥(FixedPoints.subfield ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0}) F)) F ≤ Fintype.card ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0})) := by
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-uppertri-c0|rw [Ideal.isPrime_iff]; tauto
example : ¬ (Module.finrank (↥(FixedPoints.subfield ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0}) F)) F ≤ Fintype.card ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0})) := by
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-uppertri-c0|rw [orderOf_zero]; norm_num
example : ¬ (Module.finrank (↥(FixedPoints.subfield ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0}) F)) F ≤ Fintype.card ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0})) := by
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-uppertri-c0|tauto
example : ¬ (Module.finrank (↥(FixedPoints.subfield ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0}) F)) F ≤ Fintype.card ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0})) := by
  tauto

-- TAG: TIER2-quaternion-c0|decide
example : ¬ (Module.finrank (↥(FixedPoints.subfield (Quaternion ℚ) F)) F ≤ Fintype.card (Quaternion ℚ)) := by
  decide

-- TAG: TIER2-quaternion-c0|native_decide
example : ¬ (Module.finrank (↥(FixedPoints.subfield (Quaternion ℚ) F)) F ≤ Fintype.card (Quaternion ℚ)) := by
  native_decide

-- TAG: TIER2-quaternion-c0|norm_num
example : ¬ (Module.finrank (↥(FixedPoints.subfield (Quaternion ℚ) F)) F ≤ Fintype.card (Quaternion ℚ)) := by
  norm_num

-- TAG: TIER2-quaternion-c0|simp
example : ¬ (Module.finrank (↥(FixedPoints.subfield (Quaternion ℚ) F)) F ≤ Fintype.card (Quaternion ℚ)) := by
  simp

-- TAG: TIER2-quaternion-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ¬ (Module.finrank (↥(FixedPoints.subfield (Quaternion ℚ) F)) F ≤ Fintype.card (Quaternion ℚ)) := by
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-quaternion-c0|rw [Ideal.isPrime_iff]; tauto
example : ¬ (Module.finrank (↥(FixedPoints.subfield (Quaternion ℚ) F)) F ≤ Fintype.card (Quaternion ℚ)) := by
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-quaternion-c0|rw [orderOf_zero]; norm_num
example : ¬ (Module.finrank (↥(FixedPoints.subfield (Quaternion ℚ) F)) F ≤ Fintype.card (Quaternion ℚ)) := by
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-quaternion-c0|tauto
example : ¬ (Module.finrank (↥(FixedPoints.subfield (Quaternion ℚ) F)) F ≤ Fintype.card (Quaternion ℚ)) := by
  tauto

-- TAG: TIER2-trivialring-c0|decide
example : ¬ (Module.finrank (↥(FixedPoints.subfield PUnit F)) F ≤ Fintype.card PUnit) := by
  decide

-- TAG: TIER2-trivialring-c0|native_decide
example : ¬ (Module.finrank (↥(FixedPoints.subfield PUnit F)) F ≤ Fintype.card PUnit) := by
  native_decide

-- TAG: TIER2-trivialring-c0|norm_num
example : ¬ (Module.finrank (↥(FixedPoints.subfield PUnit F)) F ≤ Fintype.card PUnit) := by
  norm_num

-- TAG: TIER2-trivialring-c0|simp
example : ¬ (Module.finrank (↥(FixedPoints.subfield PUnit F)) F ≤ Fintype.card PUnit) := by
  simp

-- TAG: TIER2-trivialring-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ¬ (Module.finrank (↥(FixedPoints.subfield PUnit F)) F ≤ Fintype.card PUnit) := by
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-trivialring-c0|rw [Ideal.isPrime_iff]; tauto
example : ¬ (Module.finrank (↥(FixedPoints.subfield PUnit F)) F ≤ Fintype.card PUnit) := by
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-trivialring-c0|rw [orderOf_zero]; norm_num
example : ¬ (Module.finrank (↥(FixedPoints.subfield PUnit F)) F ≤ Fintype.card PUnit) := by
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-trivialring-c0|tauto
example : ¬ (Module.finrank (↥(FixedPoints.subfield PUnit F)) F ≤ Fintype.card PUnit) := by
  tauto

-- TAG: TIER2-natinf-c0|decide
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ℕ∞) F)) F ≤ Fintype.card (ℕ∞)) := by
  decide

-- TAG: TIER2-natinf-c0|native_decide
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ℕ∞) F)) F ≤ Fintype.card (ℕ∞)) := by
  native_decide

-- TAG: TIER2-natinf-c0|norm_num
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ℕ∞) F)) F ≤ Fintype.card (ℕ∞)) := by
  norm_num

-- TAG: TIER2-natinf-c0|simp
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ℕ∞) F)) F ≤ Fintype.card (ℕ∞)) := by
  simp

-- TAG: TIER2-natinf-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ℕ∞) F)) F ≤ Fintype.card (ℕ∞)) := by
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-natinf-c0|rw [Ideal.isPrime_iff]; tauto
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ℕ∞) F)) F ≤ Fintype.card (ℕ∞)) := by
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-natinf-c0|rw [orderOf_zero]; norm_num
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ℕ∞) F)) F ≤ Fintype.card (ℕ∞)) := by
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-natinf-c0|tauto
example : ¬ (Module.finrank (↥(FixedPoints.subfield (ℕ∞) F)) F ≤ Fintype.card (ℕ∞)) := by
  tauto
