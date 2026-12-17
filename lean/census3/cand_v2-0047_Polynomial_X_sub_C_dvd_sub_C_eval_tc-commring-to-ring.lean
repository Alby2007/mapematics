import Mathlib
set_option maxErrors 1000000
open Polynomial
open scoped Quaternion

-- TAG: TIER1-EXACT
example : ∀ {R : Type u} {a : R} [inst : Ring R] {p : Polynomial R},
  Polynomial.X - Polynomial.C a ∣ p - Polynomial.C (Polynomial.eval a p) := by
  exact?

-- TAG: TIER1-AESOP
example : ∀ {R : Type u} {a : R} [inst : Ring R] {p : Polynomial R},
  Polynomial.X - Polynomial.C a ∣ p - Polynomial.C (Polynomial.eval a p) := by
  aesop

-- TAG: TIER2-quaternion-c0|decide
example : ∃ {a : (Quaternion ℚ)} {p : Polynomial (Quaternion ℚ)}, ¬ (Polynomial.X - Polynomial.C a ∣ p - Polynomial.C (Polynomial.eval a p)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  decide

-- TAG: TIER2-quaternion-c0|native_decide
example : ∃ {a : (Quaternion ℚ)} {p : Polynomial (Quaternion ℚ)}, ¬ (Polynomial.X - Polynomial.C a ∣ p - Polynomial.C (Polynomial.eval a p)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  native_decide

-- TAG: TIER2-quaternion-c0|norm_num
example : ∃ {a : (Quaternion ℚ)} {p : Polynomial (Quaternion ℚ)}, ¬ (Polynomial.X - Polynomial.C a ∣ p - Polynomial.C (Polynomial.eval a p)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  norm_num

-- TAG: TIER2-quaternion-c0|simp
example : ∃ {a : (Quaternion ℚ)} {p : Polynomial (Quaternion ℚ)}, ¬ (Polynomial.X - Polynomial.C a ∣ p - Polynomial.C (Polynomial.eval a p)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  simp

-- TAG: TIER2-quaternion-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {a : (Quaternion ℚ)} {p : Polynomial (Quaternion ℚ)}, ¬ (Polynomial.X - Polynomial.C a ∣ p - Polynomial.C (Polynomial.eval a p)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-quaternion-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ {a : (Quaternion ℚ)} {p : Polynomial (Quaternion ℚ)}, ¬ (Polynomial.X - Polynomial.C a ∣ p - Polynomial.C (Polynomial.eval a p)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-quaternion-c0|rw [orderOf_zero]; norm_num
example : ∃ {a : (Quaternion ℚ)} {p : Polynomial (Quaternion ℚ)}, ¬ (Polynomial.X - Polynomial.C a ∣ p - Polynomial.C (Polynomial.eval a p)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-quaternion-c0|tauto
example : ∃ {a : (Quaternion ℚ)} {p : Polynomial (Quaternion ℚ)}, ¬ (Polynomial.X - Polynomial.C a ∣ p - Polynomial.C (Polynomial.eval a p)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  tauto

-- TAG: TIER2-quaternion-c1|decide
example : ∃ {a : (Quaternion ℚ)} {p : Polynomial (Quaternion ℚ)}, ¬ (Polynomial.X - Polynomial.C a ∣ p - Polynomial.C (Polynomial.eval a p)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  decide

-- TAG: TIER2-quaternion-c1|native_decide
example : ∃ {a : (Quaternion ℚ)} {p : Polynomial (Quaternion ℚ)}, ¬ (Polynomial.X - Polynomial.C a ∣ p - Polynomial.C (Polynomial.eval a p)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  native_decide

-- TAG: TIER2-quaternion-c1|norm_num
example : ∃ {a : (Quaternion ℚ)} {p : Polynomial (Quaternion ℚ)}, ¬ (Polynomial.X - Polynomial.C a ∣ p - Polynomial.C (Polynomial.eval a p)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  norm_num

-- TAG: TIER2-quaternion-c1|simp
example : ∃ {a : (Quaternion ℚ)} {p : Polynomial (Quaternion ℚ)}, ¬ (Polynomial.X - Polynomial.C a ∣ p - Polynomial.C (Polynomial.eval a p)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  simp

-- TAG: TIER2-quaternion-c1|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {a : (Quaternion ℚ)} {p : Polynomial (Quaternion ℚ)}, ¬ (Polynomial.X - Polynomial.C a ∣ p - Polynomial.C (Polynomial.eval a p)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-quaternion-c1|rw [Ideal.isPrime_iff]; tauto
example : ∃ {a : (Quaternion ℚ)} {p : Polynomial (Quaternion ℚ)}, ¬ (Polynomial.X - Polynomial.C a ∣ p - Polynomial.C (Polynomial.eval a p)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-quaternion-c1|rw [orderOf_zero]; norm_num
example : ∃ {a : (Quaternion ℚ)} {p : Polynomial (Quaternion ℚ)}, ¬ (Polynomial.X - Polynomial.C a ∣ p - Polynomial.C (Polynomial.eval a p)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-quaternion-c1|tauto
example : ∃ {a : (Quaternion ℚ)} {p : Polynomial (Quaternion ℚ)}, ¬ (Polynomial.X - Polynomial.C a ∣ p - Polynomial.C (Polynomial.eval a p)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  tauto
