import Mathlib
open Polynomial
open scoped Quaternion

-- TAG: TIER1-EXACT
example : ∀ {F : Type u_3} {K : Type u_4} {L : Type u_5} [inst : CommRing F] [IsDomain F] [inst_1 : Field K] [inst_2 : Algebra F K]
  [inst_3 : Field L] [inst_4 : Algebra F L] [Finite L], Nonempty (K →ₐ[F] L) ↔ Module.finrank F K ∣ Module.finrank F L := by
  exact?

-- TAG: TIER1-AESOP
example : ∀ {F : Type u_3} {K : Type u_4} {L : Type u_5} [inst : CommRing F] [IsDomain F] [inst_1 : Field K] [inst_2 : Algebra F K]
  [inst_3 : Field L] [inst_4 : Algebra F L] [Finite L], Nonempty (K →ₐ[F] L) ↔ Module.finrank F K ∣ Module.finrank F L := by
  aesop

-- TAG: TIER2-zmod2-c0|decide
example : ¬ (Nonempty (K →ₐ[(ZMod 2)] L) ↔ Module.finrank (ZMod 2) K ∣ Module.finrank (ZMod 2) L) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  decide

-- TAG: TIER2-zmod2-c0|native_decide
example : ¬ (Nonempty (K →ₐ[(ZMod 2)] L) ↔ Module.finrank (ZMod 2) K ∣ Module.finrank (ZMod 2) L) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  native_decide

-- TAG: TIER2-zmod2-c0|norm_num
example : ¬ (Nonempty (K →ₐ[(ZMod 2)] L) ↔ Module.finrank (ZMod 2) K ∣ Module.finrank (ZMod 2) L) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  norm_num

-- TAG: TIER2-zmod2-c0|simp
example : ¬ (Nonempty (K →ₐ[(ZMod 2)] L) ↔ Module.finrank (ZMod 2) K ∣ Module.finrank (ZMod 2) L) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  simp

-- TAG: TIER2-zmod2-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ¬ (Nonempty (K →ₐ[(ZMod 2)] L) ↔ Module.finrank (ZMod 2) K ∣ Module.finrank (ZMod 2) L) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod2-c0|rw [Ideal.isPrime_iff]; tauto
example : ¬ (Nonempty (K →ₐ[(ZMod 2)] L) ↔ Module.finrank (ZMod 2) K ∣ Module.finrank (ZMod 2) L) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod2-c0|rw [orderOf_zero]; norm_num
example : ¬ (Nonempty (K →ₐ[(ZMod 2)] L) ↔ Module.finrank (ZMod 2) K ∣ Module.finrank (ZMod 2) L) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod2-c0|tauto
example : ¬ (Nonempty (K →ₐ[(ZMod 2)] L) ↔ Module.finrank (ZMod 2) K ∣ Module.finrank (ZMod 2) L) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  tauto

-- TAG: TIER2-zmod3-c0|decide
example : ¬ (Nonempty (K →ₐ[(ZMod 3)] L) ↔ Module.finrank (ZMod 3) K ∣ Module.finrank (ZMod 3) L) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  decide

-- TAG: TIER2-zmod3-c0|native_decide
example : ¬ (Nonempty (K →ₐ[(ZMod 3)] L) ↔ Module.finrank (ZMod 3) K ∣ Module.finrank (ZMod 3) L) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  native_decide

-- TAG: TIER2-zmod3-c0|norm_num
example : ¬ (Nonempty (K →ₐ[(ZMod 3)] L) ↔ Module.finrank (ZMod 3) K ∣ Module.finrank (ZMod 3) L) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  norm_num

-- TAG: TIER2-zmod3-c0|simp
example : ¬ (Nonempty (K →ₐ[(ZMod 3)] L) ↔ Module.finrank (ZMod 3) K ∣ Module.finrank (ZMod 3) L) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  simp

-- TAG: TIER2-zmod3-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ¬ (Nonempty (K →ₐ[(ZMod 3)] L) ↔ Module.finrank (ZMod 3) K ∣ Module.finrank (ZMod 3) L) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod3-c0|rw [Ideal.isPrime_iff]; tauto
example : ¬ (Nonempty (K →ₐ[(ZMod 3)] L) ↔ Module.finrank (ZMod 3) K ∣ Module.finrank (ZMod 3) L) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod3-c0|rw [orderOf_zero]; norm_num
example : ¬ (Nonempty (K →ₐ[(ZMod 3)] L) ↔ Module.finrank (ZMod 3) K ∣ Module.finrank (ZMod 3) L) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod3-c0|tauto
example : ¬ (Nonempty (K →ₐ[(ZMod 3)] L) ↔ Module.finrank (ZMod 3) K ∣ Module.finrank (ZMod 3) L) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  tauto

-- TAG: TIER2-zmod4-c0|decide
example : ¬ (Nonempty (K →ₐ[(ZMod 4)] L) ↔ Module.finrank (ZMod 4) K ∣ Module.finrank (ZMod 4) L) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  decide

-- TAG: TIER2-zmod4-c0|native_decide
example : ¬ (Nonempty (K →ₐ[(ZMod 4)] L) ↔ Module.finrank (ZMod 4) K ∣ Module.finrank (ZMod 4) L) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  native_decide

-- TAG: TIER2-zmod4-c0|norm_num
example : ¬ (Nonempty (K →ₐ[(ZMod 4)] L) ↔ Module.finrank (ZMod 4) K ∣ Module.finrank (ZMod 4) L) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  norm_num

-- TAG: TIER2-zmod4-c0|simp
example : ¬ (Nonempty (K →ₐ[(ZMod 4)] L) ↔ Module.finrank (ZMod 4) K ∣ Module.finrank (ZMod 4) L) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  simp

-- TAG: TIER2-zmod4-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ¬ (Nonempty (K →ₐ[(ZMod 4)] L) ↔ Module.finrank (ZMod 4) K ∣ Module.finrank (ZMod 4) L) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod4-c0|rw [Ideal.isPrime_iff]; tauto
example : ¬ (Nonempty (K →ₐ[(ZMod 4)] L) ↔ Module.finrank (ZMod 4) K ∣ Module.finrank (ZMod 4) L) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod4-c0|rw [orderOf_zero]; norm_num
example : ¬ (Nonempty (K →ₐ[(ZMod 4)] L) ↔ Module.finrank (ZMod 4) K ∣ Module.finrank (ZMod 4) L) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod4-c0|tauto
example : ¬ (Nonempty (K →ₐ[(ZMod 4)] L) ↔ Module.finrank (ZMod 4) K ∣ Module.finrank (ZMod 4) L) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  tauto

-- TAG: TIER2-zmod6-c0|decide
example : ¬ (Nonempty (K →ₐ[(ZMod 6)] L) ↔ Module.finrank (ZMod 6) K ∣ Module.finrank (ZMod 6) L) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  decide

-- TAG: TIER2-zmod6-c0|native_decide
example : ¬ (Nonempty (K →ₐ[(ZMod 6)] L) ↔ Module.finrank (ZMod 6) K ∣ Module.finrank (ZMod 6) L) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  native_decide

-- TAG: TIER2-zmod6-c0|norm_num
example : ¬ (Nonempty (K →ₐ[(ZMod 6)] L) ↔ Module.finrank (ZMod 6) K ∣ Module.finrank (ZMod 6) L) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  norm_num

-- TAG: TIER2-zmod6-c0|simp
example : ¬ (Nonempty (K →ₐ[(ZMod 6)] L) ↔ Module.finrank (ZMod 6) K ∣ Module.finrank (ZMod 6) L) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  simp

-- TAG: TIER2-zmod6-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ¬ (Nonempty (K →ₐ[(ZMod 6)] L) ↔ Module.finrank (ZMod 6) K ∣ Module.finrank (ZMod 6) L) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod6-c0|rw [Ideal.isPrime_iff]; tauto
example : ¬ (Nonempty (K →ₐ[(ZMod 6)] L) ↔ Module.finrank (ZMod 6) K ∣ Module.finrank (ZMod 6) L) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod6-c0|rw [orderOf_zero]; norm_num
example : ¬ (Nonempty (K →ₐ[(ZMod 6)] L) ↔ Module.finrank (ZMod 6) K ∣ Module.finrank (ZMod 6) L) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod6-c0|tauto
example : ¬ (Nonempty (K →ₐ[(ZMod 6)] L) ↔ Module.finrank (ZMod 6) K ∣ Module.finrank (ZMod 6) L) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  tauto

-- TAG: TIER2-zmod8-c0|decide
example : ¬ (Nonempty (K →ₐ[(ZMod 8)] L) ↔ Module.finrank (ZMod 8) K ∣ Module.finrank (ZMod 8) L) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  decide

-- TAG: TIER2-zmod8-c0|native_decide
example : ¬ (Nonempty (K →ₐ[(ZMod 8)] L) ↔ Module.finrank (ZMod 8) K ∣ Module.finrank (ZMod 8) L) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  native_decide

-- TAG: TIER2-zmod8-c0|norm_num
example : ¬ (Nonempty (K →ₐ[(ZMod 8)] L) ↔ Module.finrank (ZMod 8) K ∣ Module.finrank (ZMod 8) L) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  norm_num

-- TAG: TIER2-zmod8-c0|simp
example : ¬ (Nonempty (K →ₐ[(ZMod 8)] L) ↔ Module.finrank (ZMod 8) K ∣ Module.finrank (ZMod 8) L) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  simp

-- TAG: TIER2-zmod8-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ¬ (Nonempty (K →ₐ[(ZMod 8)] L) ↔ Module.finrank (ZMod 8) K ∣ Module.finrank (ZMod 8) L) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod8-c0|rw [Ideal.isPrime_iff]; tauto
example : ¬ (Nonempty (K →ₐ[(ZMod 8)] L) ↔ Module.finrank (ZMod 8) K ∣ Module.finrank (ZMod 8) L) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod8-c0|rw [orderOf_zero]; norm_num
example : ¬ (Nonempty (K →ₐ[(ZMod 8)] L) ↔ Module.finrank (ZMod 8) K ∣ Module.finrank (ZMod 8) L) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod8-c0|tauto
example : ¬ (Nonempty (K →ₐ[(ZMod 8)] L) ↔ Module.finrank (ZMod 8) K ∣ Module.finrank (ZMod 8) L) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  tauto

-- TAG: TIER2-zmod2xzmod2-c0|decide
example : ¬ (Nonempty (K →ₐ[(ZMod 2 × ZMod 2)] L) ↔ Module.finrank (ZMod 2 × ZMod 2) K ∣ Module.finrank (ZMod 2 × ZMod 2) L) := by
  decide

-- TAG: TIER2-zmod2xzmod2-c0|native_decide
example : ¬ (Nonempty (K →ₐ[(ZMod 2 × ZMod 2)] L) ↔ Module.finrank (ZMod 2 × ZMod 2) K ∣ Module.finrank (ZMod 2 × ZMod 2) L) := by
  native_decide

-- TAG: TIER2-zmod2xzmod2-c0|norm_num
example : ¬ (Nonempty (K →ₐ[(ZMod 2 × ZMod 2)] L) ↔ Module.finrank (ZMod 2 × ZMod 2) K ∣ Module.finrank (ZMod 2 × ZMod 2) L) := by
  norm_num

-- TAG: TIER2-zmod2xzmod2-c0|simp
example : ¬ (Nonempty (K →ₐ[(ZMod 2 × ZMod 2)] L) ↔ Module.finrank (ZMod 2 × ZMod 2) K ∣ Module.finrank (ZMod 2 × ZMod 2) L) := by
  simp

-- TAG: TIER2-zmod2xzmod2-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ¬ (Nonempty (K →ₐ[(ZMod 2 × ZMod 2)] L) ↔ Module.finrank (ZMod 2 × ZMod 2) K ∣ Module.finrank (ZMod 2 × ZMod 2) L) := by
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod2xzmod2-c0|rw [Ideal.isPrime_iff]; tauto
example : ¬ (Nonempty (K →ₐ[(ZMod 2 × ZMod 2)] L) ↔ Module.finrank (ZMod 2 × ZMod 2) K ∣ Module.finrank (ZMod 2 × ZMod 2) L) := by
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod2xzmod2-c0|rw [orderOf_zero]; norm_num
example : ¬ (Nonempty (K →ₐ[(ZMod 2 × ZMod 2)] L) ↔ Module.finrank (ZMod 2 × ZMod 2) K ∣ Module.finrank (ZMod 2 × ZMod 2) L) := by
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod2xzmod2-c0|tauto
example : ¬ (Nonempty (K →ₐ[(ZMod 2 × ZMod 2)] L) ↔ Module.finrank (ZMod 2 × ZMod 2) K ∣ Module.finrank (ZMod 2 × ZMod 2) L) := by
  tauto

-- TAG: TIER2-multnat-c0|decide
example : ¬ (Nonempty (K →ₐ[(Multiplicative ℕ)] L) ↔ Module.finrank (Multiplicative ℕ) K ∣ Module.finrank (Multiplicative ℕ) L) := by
  decide

-- TAG: TIER2-multnat-c0|native_decide
example : ¬ (Nonempty (K →ₐ[(Multiplicative ℕ)] L) ↔ Module.finrank (Multiplicative ℕ) K ∣ Module.finrank (Multiplicative ℕ) L) := by
  native_decide

-- TAG: TIER2-multnat-c0|norm_num
example : ¬ (Nonempty (K →ₐ[(Multiplicative ℕ)] L) ↔ Module.finrank (Multiplicative ℕ) K ∣ Module.finrank (Multiplicative ℕ) L) := by
  norm_num

-- TAG: TIER2-multnat-c0|simp
example : ¬ (Nonempty (K →ₐ[(Multiplicative ℕ)] L) ↔ Module.finrank (Multiplicative ℕ) K ∣ Module.finrank (Multiplicative ℕ) L) := by
  simp

-- TAG: TIER2-multnat-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ¬ (Nonempty (K →ₐ[(Multiplicative ℕ)] L) ↔ Module.finrank (Multiplicative ℕ) K ∣ Module.finrank (Multiplicative ℕ) L) := by
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-multnat-c0|rw [Ideal.isPrime_iff]; tauto
example : ¬ (Nonempty (K →ₐ[(Multiplicative ℕ)] L) ↔ Module.finrank (Multiplicative ℕ) K ∣ Module.finrank (Multiplicative ℕ) L) := by
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-multnat-c0|rw [orderOf_zero]; norm_num
example : ¬ (Nonempty (K →ₐ[(Multiplicative ℕ)] L) ↔ Module.finrank (Multiplicative ℕ) K ∣ Module.finrank (Multiplicative ℕ) L) := by
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-multnat-c0|tauto
example : ¬ (Nonempty (K →ₐ[(Multiplicative ℕ)] L) ↔ Module.finrank (Multiplicative ℕ) K ∣ Module.finrank (Multiplicative ℕ) L) := by
  tauto

-- TAG: TIER2-multint-c0|decide
example : ¬ (Nonempty (K →ₐ[(Multiplicative ℤ)] L) ↔ Module.finrank (Multiplicative ℤ) K ∣ Module.finrank (Multiplicative ℤ) L) := by
  decide

-- TAG: TIER2-multint-c0|native_decide
example : ¬ (Nonempty (K →ₐ[(Multiplicative ℤ)] L) ↔ Module.finrank (Multiplicative ℤ) K ∣ Module.finrank (Multiplicative ℤ) L) := by
  native_decide

-- TAG: TIER2-multint-c0|norm_num
example : ¬ (Nonempty (K →ₐ[(Multiplicative ℤ)] L) ↔ Module.finrank (Multiplicative ℤ) K ∣ Module.finrank (Multiplicative ℤ) L) := by
  norm_num

-- TAG: TIER2-multint-c0|simp
example : ¬ (Nonempty (K →ₐ[(Multiplicative ℤ)] L) ↔ Module.finrank (Multiplicative ℤ) K ∣ Module.finrank (Multiplicative ℤ) L) := by
  simp

-- TAG: TIER2-multint-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ¬ (Nonempty (K →ₐ[(Multiplicative ℤ)] L) ↔ Module.finrank (Multiplicative ℤ) K ∣ Module.finrank (Multiplicative ℤ) L) := by
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-multint-c0|rw [Ideal.isPrime_iff]; tauto
example : ¬ (Nonempty (K →ₐ[(Multiplicative ℤ)] L) ↔ Module.finrank (Multiplicative ℤ) K ∣ Module.finrank (Multiplicative ℤ) L) := by
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-multint-c0|rw [orderOf_zero]; norm_num
example : ¬ (Nonempty (K →ₐ[(Multiplicative ℤ)] L) ↔ Module.finrank (Multiplicative ℤ) K ∣ Module.finrank (Multiplicative ℤ) L) := by
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-multint-c0|tauto
example : ¬ (Nonempty (K →ₐ[(Multiplicative ℤ)] L) ↔ Module.finrank (Multiplicative ℤ) K ∣ Module.finrank (Multiplicative ℤ) L) := by
  tauto

-- TAG: TIER2-s3-c0|decide
example : ¬ (Nonempty (K →ₐ[(Equiv.Perm (Fin 3))] L) ↔ Module.finrank (Equiv.Perm (Fin 3)) K ∣ Module.finrank (Equiv.Perm (Fin 3)) L) := by
  decide

-- TAG: TIER2-s3-c0|native_decide
example : ¬ (Nonempty (K →ₐ[(Equiv.Perm (Fin 3))] L) ↔ Module.finrank (Equiv.Perm (Fin 3)) K ∣ Module.finrank (Equiv.Perm (Fin 3)) L) := by
  native_decide

-- TAG: TIER2-s3-c0|norm_num
example : ¬ (Nonempty (K →ₐ[(Equiv.Perm (Fin 3))] L) ↔ Module.finrank (Equiv.Perm (Fin 3)) K ∣ Module.finrank (Equiv.Perm (Fin 3)) L) := by
  norm_num

-- TAG: TIER2-s3-c0|simp
example : ¬ (Nonempty (K →ₐ[(Equiv.Perm (Fin 3))] L) ↔ Module.finrank (Equiv.Perm (Fin 3)) K ∣ Module.finrank (Equiv.Perm (Fin 3)) L) := by
  simp

-- TAG: TIER2-s3-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ¬ (Nonempty (K →ₐ[(Equiv.Perm (Fin 3))] L) ↔ Module.finrank (Equiv.Perm (Fin 3)) K ∣ Module.finrank (Equiv.Perm (Fin 3)) L) := by
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-s3-c0|rw [Ideal.isPrime_iff]; tauto
example : ¬ (Nonempty (K →ₐ[(Equiv.Perm (Fin 3))] L) ↔ Module.finrank (Equiv.Perm (Fin 3)) K ∣ Module.finrank (Equiv.Perm (Fin 3)) L) := by
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-s3-c0|rw [orderOf_zero]; norm_num
example : ¬ (Nonempty (K →ₐ[(Equiv.Perm (Fin 3))] L) ↔ Module.finrank (Equiv.Perm (Fin 3)) K ∣ Module.finrank (Equiv.Perm (Fin 3)) L) := by
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-s3-c0|tauto
example : ¬ (Nonempty (K →ₐ[(Equiv.Perm (Fin 3))] L) ↔ Module.finrank (Equiv.Perm (Fin 3)) K ∣ Module.finrank (Equiv.Perm (Fin 3)) L) := by
  tauto

-- TAG: TIER2-matzmod2-c0|decide
example : ¬ (Nonempty (K →ₐ[(Matrix (Fin 2) (Fin 2) (ZMod 2))] L) ↔ Module.finrank (Matrix (Fin 2) (Fin 2) (ZMod 2)) K ∣ Module.finrank (Matrix (Fin 2) (Fin 2) (ZMod 2)) L) := by
  decide

-- TAG: TIER2-matzmod2-c0|native_decide
example : ¬ (Nonempty (K →ₐ[(Matrix (Fin 2) (Fin 2) (ZMod 2))] L) ↔ Module.finrank (Matrix (Fin 2) (Fin 2) (ZMod 2)) K ∣ Module.finrank (Matrix (Fin 2) (Fin 2) (ZMod 2)) L) := by
  native_decide

-- TAG: TIER2-matzmod2-c0|norm_num
example : ¬ (Nonempty (K →ₐ[(Matrix (Fin 2) (Fin 2) (ZMod 2))] L) ↔ Module.finrank (Matrix (Fin 2) (Fin 2) (ZMod 2)) K ∣ Module.finrank (Matrix (Fin 2) (Fin 2) (ZMod 2)) L) := by
  norm_num

-- TAG: TIER2-matzmod2-c0|simp
example : ¬ (Nonempty (K →ₐ[(Matrix (Fin 2) (Fin 2) (ZMod 2))] L) ↔ Module.finrank (Matrix (Fin 2) (Fin 2) (ZMod 2)) K ∣ Module.finrank (Matrix (Fin 2) (Fin 2) (ZMod 2)) L) := by
  simp

-- TAG: TIER2-matzmod2-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ¬ (Nonempty (K →ₐ[(Matrix (Fin 2) (Fin 2) (ZMod 2))] L) ↔ Module.finrank (Matrix (Fin 2) (Fin 2) (ZMod 2)) K ∣ Module.finrank (Matrix (Fin 2) (Fin 2) (ZMod 2)) L) := by
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-matzmod2-c0|rw [Ideal.isPrime_iff]; tauto
example : ¬ (Nonempty (K →ₐ[(Matrix (Fin 2) (Fin 2) (ZMod 2))] L) ↔ Module.finrank (Matrix (Fin 2) (Fin 2) (ZMod 2)) K ∣ Module.finrank (Matrix (Fin 2) (Fin 2) (ZMod 2)) L) := by
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-matzmod2-c0|rw [orderOf_zero]; norm_num
example : ¬ (Nonempty (K →ₐ[(Matrix (Fin 2) (Fin 2) (ZMod 2))] L) ↔ Module.finrank (Matrix (Fin 2) (Fin 2) (ZMod 2)) K ∣ Module.finrank (Matrix (Fin 2) (Fin 2) (ZMod 2)) L) := by
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-matzmod2-c0|tauto
example : ¬ (Nonempty (K →ₐ[(Matrix (Fin 2) (Fin 2) (ZMod 2))] L) ↔ Module.finrank (Matrix (Fin 2) (Fin 2) (ZMod 2)) K ∣ Module.finrank (Matrix (Fin 2) (Fin 2) (ZMod 2)) L) := by
  tauto

-- TAG: TIER2-uppertri-c0|decide
example : ¬ (Nonempty (K →ₐ[({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0})] L) ↔ Module.finrank ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0}) K ∣ Module.finrank ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0}) L) := by
  decide

-- TAG: TIER2-uppertri-c0|native_decide
example : ¬ (Nonempty (K →ₐ[({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0})] L) ↔ Module.finrank ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0}) K ∣ Module.finrank ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0}) L) := by
  native_decide

-- TAG: TIER2-uppertri-c0|norm_num
example : ¬ (Nonempty (K →ₐ[({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0})] L) ↔ Module.finrank ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0}) K ∣ Module.finrank ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0}) L) := by
  norm_num

-- TAG: TIER2-uppertri-c0|simp
example : ¬ (Nonempty (K →ₐ[({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0})] L) ↔ Module.finrank ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0}) K ∣ Module.finrank ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0}) L) := by
  simp

-- TAG: TIER2-uppertri-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ¬ (Nonempty (K →ₐ[({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0})] L) ↔ Module.finrank ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0}) K ∣ Module.finrank ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0}) L) := by
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-uppertri-c0|rw [Ideal.isPrime_iff]; tauto
example : ¬ (Nonempty (K →ₐ[({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0})] L) ↔ Module.finrank ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0}) K ∣ Module.finrank ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0}) L) := by
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-uppertri-c0|rw [orderOf_zero]; norm_num
example : ¬ (Nonempty (K →ₐ[({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0})] L) ↔ Module.finrank ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0}) K ∣ Module.finrank ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0}) L) := by
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-uppertri-c0|tauto
example : ¬ (Nonempty (K →ₐ[({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0})] L) ↔ Module.finrank ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0}) K ∣ Module.finrank ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0}) L) := by
  tauto

-- TAG: TIER2-quaternion-c0|decide
example : ¬ (Nonempty (K →ₐ[(Quaternion ℚ)] L) ↔ Module.finrank (Quaternion ℚ) K ∣ Module.finrank (Quaternion ℚ) L) := by
  decide

-- TAG: TIER2-quaternion-c0|native_decide
example : ¬ (Nonempty (K →ₐ[(Quaternion ℚ)] L) ↔ Module.finrank (Quaternion ℚ) K ∣ Module.finrank (Quaternion ℚ) L) := by
  native_decide

-- TAG: TIER2-quaternion-c0|norm_num
example : ¬ (Nonempty (K →ₐ[(Quaternion ℚ)] L) ↔ Module.finrank (Quaternion ℚ) K ∣ Module.finrank (Quaternion ℚ) L) := by
  norm_num

-- TAG: TIER2-quaternion-c0|simp
example : ¬ (Nonempty (K →ₐ[(Quaternion ℚ)] L) ↔ Module.finrank (Quaternion ℚ) K ∣ Module.finrank (Quaternion ℚ) L) := by
  simp

-- TAG: TIER2-quaternion-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ¬ (Nonempty (K →ₐ[(Quaternion ℚ)] L) ↔ Module.finrank (Quaternion ℚ) K ∣ Module.finrank (Quaternion ℚ) L) := by
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-quaternion-c0|rw [Ideal.isPrime_iff]; tauto
example : ¬ (Nonempty (K →ₐ[(Quaternion ℚ)] L) ↔ Module.finrank (Quaternion ℚ) K ∣ Module.finrank (Quaternion ℚ) L) := by
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-quaternion-c0|rw [orderOf_zero]; norm_num
example : ¬ (Nonempty (K →ₐ[(Quaternion ℚ)] L) ↔ Module.finrank (Quaternion ℚ) K ∣ Module.finrank (Quaternion ℚ) L) := by
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-quaternion-c0|tauto
example : ¬ (Nonempty (K →ₐ[(Quaternion ℚ)] L) ↔ Module.finrank (Quaternion ℚ) K ∣ Module.finrank (Quaternion ℚ) L) := by
  tauto

-- TAG: TIER2-trivialring-c0|decide
example : ¬ (Nonempty (K →ₐ[PUnit] L) ↔ Module.finrank PUnit K ∣ Module.finrank PUnit L) := by
  decide

-- TAG: TIER2-trivialring-c0|native_decide
example : ¬ (Nonempty (K →ₐ[PUnit] L) ↔ Module.finrank PUnit K ∣ Module.finrank PUnit L) := by
  native_decide

-- TAG: TIER2-trivialring-c0|norm_num
example : ¬ (Nonempty (K →ₐ[PUnit] L) ↔ Module.finrank PUnit K ∣ Module.finrank PUnit L) := by
  norm_num

-- TAG: TIER2-trivialring-c0|simp
example : ¬ (Nonempty (K →ₐ[PUnit] L) ↔ Module.finrank PUnit K ∣ Module.finrank PUnit L) := by
  simp

-- TAG: TIER2-trivialring-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ¬ (Nonempty (K →ₐ[PUnit] L) ↔ Module.finrank PUnit K ∣ Module.finrank PUnit L) := by
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-trivialring-c0|rw [Ideal.isPrime_iff]; tauto
example : ¬ (Nonempty (K →ₐ[PUnit] L) ↔ Module.finrank PUnit K ∣ Module.finrank PUnit L) := by
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-trivialring-c0|rw [orderOf_zero]; norm_num
example : ¬ (Nonempty (K →ₐ[PUnit] L) ↔ Module.finrank PUnit K ∣ Module.finrank PUnit L) := by
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-trivialring-c0|tauto
example : ¬ (Nonempty (K →ₐ[PUnit] L) ↔ Module.finrank PUnit K ∣ Module.finrank PUnit L) := by
  tauto

-- TAG: TIER2-natinf-c0|decide
example : ¬ (Nonempty (K →ₐ[(ℕ∞)] L) ↔ Module.finrank (ℕ∞) K ∣ Module.finrank (ℕ∞) L) := by
  decide

-- TAG: TIER2-natinf-c0|native_decide
example : ¬ (Nonempty (K →ₐ[(ℕ∞)] L) ↔ Module.finrank (ℕ∞) K ∣ Module.finrank (ℕ∞) L) := by
  native_decide

-- TAG: TIER2-natinf-c0|norm_num
example : ¬ (Nonempty (K →ₐ[(ℕ∞)] L) ↔ Module.finrank (ℕ∞) K ∣ Module.finrank (ℕ∞) L) := by
  norm_num

-- TAG: TIER2-natinf-c0|simp
example : ¬ (Nonempty (K →ₐ[(ℕ∞)] L) ↔ Module.finrank (ℕ∞) K ∣ Module.finrank (ℕ∞) L) := by
  simp

-- TAG: TIER2-natinf-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ¬ (Nonempty (K →ₐ[(ℕ∞)] L) ↔ Module.finrank (ℕ∞) K ∣ Module.finrank (ℕ∞) L) := by
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-natinf-c0|rw [Ideal.isPrime_iff]; tauto
example : ¬ (Nonempty (K →ₐ[(ℕ∞)] L) ↔ Module.finrank (ℕ∞) K ∣ Module.finrank (ℕ∞) L) := by
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-natinf-c0|rw [orderOf_zero]; norm_num
example : ¬ (Nonempty (K →ₐ[(ℕ∞)] L) ↔ Module.finrank (ℕ∞) K ∣ Module.finrank (ℕ∞) L) := by
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-natinf-c0|tauto
example : ¬ (Nonempty (K →ₐ[(ℕ∞)] L) ↔ Module.finrank (ℕ∞) K ∣ Module.finrank (ℕ∞) L) := by
  tauto
