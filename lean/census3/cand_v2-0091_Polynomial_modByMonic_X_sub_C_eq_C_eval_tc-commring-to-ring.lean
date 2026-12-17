import Mathlib
set_option maxErrors 1000000
open Polynomial
open scoped Quaternion

-- TAG: TIER1-EXACT
example : ∀ {R : Type u} [inst : Ring R] (p : Polynomial R) (a : R),
  p %ₘ (Polynomial.X - Polynomial.C a) = Polynomial.C (Polynomial.eval a p) := by
  exact?

-- TAG: TIER1-AESOP
example : ∀ {R : Type u} [inst : Ring R] (p : Polynomial R) (a : R),
  p %ₘ (Polynomial.X - Polynomial.C a) = Polynomial.C (Polynomial.eval a p) := by
  aesop

-- TAG: TIER2-quaternion-c0|decide
example : ∃ (p : Polynomial (Quaternion ℚ)) (a : (Quaternion ℚ)), ¬ (p %ₘ (Polynomial.X - Polynomial.C a) = Polynomial.C (Polynomial.eval a p)) := by
  refine ⟨(Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), (⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  decide

-- TAG: TIER2-quaternion-c0|native_decide
example : ∃ (p : Polynomial (Quaternion ℚ)) (a : (Quaternion ℚ)), ¬ (p %ₘ (Polynomial.X - Polynomial.C a) = Polynomial.C (Polynomial.eval a p)) := by
  refine ⟨(Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), (⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  native_decide

-- TAG: TIER2-quaternion-c0|norm_num
example : ∃ (p : Polynomial (Quaternion ℚ)) (a : (Quaternion ℚ)), ¬ (p %ₘ (Polynomial.X - Polynomial.C a) = Polynomial.C (Polynomial.eval a p)) := by
  refine ⟨(Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), (⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  norm_num

-- TAG: TIER2-quaternion-c0|simp
example : ∃ (p : Polynomial (Quaternion ℚ)) (a : (Quaternion ℚ)), ¬ (p %ₘ (Polynomial.X - Polynomial.C a) = Polynomial.C (Polynomial.eval a p)) := by
  refine ⟨(Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), (⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  simp

-- TAG: TIER2-quaternion-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ (p : Polynomial (Quaternion ℚ)) (a : (Quaternion ℚ)), ¬ (p %ₘ (Polynomial.X - Polynomial.C a) = Polynomial.C (Polynomial.eval a p)) := by
  refine ⟨(Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), (⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-quaternion-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ (p : Polynomial (Quaternion ℚ)) (a : (Quaternion ℚ)), ¬ (p %ₘ (Polynomial.X - Polynomial.C a) = Polynomial.C (Polynomial.eval a p)) := by
  refine ⟨(Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), (⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-quaternion-c0|rw [orderOf_zero]; norm_num
example : ∃ (p : Polynomial (Quaternion ℚ)) (a : (Quaternion ℚ)), ¬ (p %ₘ (Polynomial.X - Polynomial.C a) = Polynomial.C (Polynomial.eval a p)) := by
  refine ⟨(Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), (⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-quaternion-c0|tauto
example : ∃ (p : Polynomial (Quaternion ℚ)) (a : (Quaternion ℚ)), ¬ (p %ₘ (Polynomial.X - Polynomial.C a) = Polynomial.C (Polynomial.eval a p)) := by
  refine ⟨(Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), (⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  tauto

-- TAG: TIER2-quaternion-c1|decide
example : ∃ (p : Polynomial (Quaternion ℚ)) (a : (Quaternion ℚ)), ¬ (p %ₘ (Polynomial.X - Polynomial.C a) = Polynomial.C (Polynomial.eval a p)) := by
  refine ⟨(Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), (⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  decide

-- TAG: TIER2-quaternion-c1|native_decide
example : ∃ (p : Polynomial (Quaternion ℚ)) (a : (Quaternion ℚ)), ¬ (p %ₘ (Polynomial.X - Polynomial.C a) = Polynomial.C (Polynomial.eval a p)) := by
  refine ⟨(Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), (⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  native_decide

-- TAG: TIER2-quaternion-c1|norm_num
example : ∃ (p : Polynomial (Quaternion ℚ)) (a : (Quaternion ℚ)), ¬ (p %ₘ (Polynomial.X - Polynomial.C a) = Polynomial.C (Polynomial.eval a p)) := by
  refine ⟨(Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), (⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  norm_num

-- TAG: TIER2-quaternion-c1|simp
example : ∃ (p : Polynomial (Quaternion ℚ)) (a : (Quaternion ℚ)), ¬ (p %ₘ (Polynomial.X - Polynomial.C a) = Polynomial.C (Polynomial.eval a p)) := by
  refine ⟨(Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), (⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  simp

-- TAG: TIER2-quaternion-c1|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ (p : Polynomial (Quaternion ℚ)) (a : (Quaternion ℚ)), ¬ (p %ₘ (Polynomial.X - Polynomial.C a) = Polynomial.C (Polynomial.eval a p)) := by
  refine ⟨(Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), (⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-quaternion-c1|rw [Ideal.isPrime_iff]; tauto
example : ∃ (p : Polynomial (Quaternion ℚ)) (a : (Quaternion ℚ)), ¬ (p %ₘ (Polynomial.X - Polynomial.C a) = Polynomial.C (Polynomial.eval a p)) := by
  refine ⟨(Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), (⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-quaternion-c1|rw [orderOf_zero]; norm_num
example : ∃ (p : Polynomial (Quaternion ℚ)) (a : (Quaternion ℚ)), ¬ (p %ₘ (Polynomial.X - Polynomial.C a) = Polynomial.C (Polynomial.eval a p)) := by
  refine ⟨(Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), (⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-quaternion-c1|tauto
example : ∃ (p : Polynomial (Quaternion ℚ)) (a : (Quaternion ℚ)), ¬ (p %ₘ (Polynomial.X - Polynomial.C a) = Polynomial.C (Polynomial.eval a p)) := by
  refine ⟨(Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), (⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  tauto
