import Mathlib
set_option maxErrors 1000000
open Polynomial
open scoped Quaternion

-- TAG: TIER1-EXACT
example : ∀ {R : Type u} [inst : CommRing R] [NoZeroDivisors R] {a p : Polynomial R}, p.Monic → a ∣ p → IsUnit a.leadingCoeff := by
  exact?

-- TAG: TIER1-AESOP
example : ∀ {R : Type u} [inst : CommRing R] [NoZeroDivisors R] {a p : Polynomial R}, p.Monic → a ∣ p → IsUnit a.leadingCoeff := by
  aesop

-- TAG: TIER2-quaternion-c0|decide
example : ∃ {a p : Polynomial (Quaternion ℚ)}, ¬ (p.Monic → a ∣ p → IsUnit a.leadingCoeff) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  decide

-- TAG: TIER2-quaternion-c0|native_decide
example : ∃ {a p : Polynomial (Quaternion ℚ)}, ¬ (p.Monic → a ∣ p → IsUnit a.leadingCoeff) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  native_decide

-- TAG: TIER2-quaternion-c0|norm_num
example : ∃ {a p : Polynomial (Quaternion ℚ)}, ¬ (p.Monic → a ∣ p → IsUnit a.leadingCoeff) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  norm_num

-- TAG: TIER2-quaternion-c0|simp
example : ∃ {a p : Polynomial (Quaternion ℚ)}, ¬ (p.Monic → a ∣ p → IsUnit a.leadingCoeff) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  simp

-- TAG: TIER2-quaternion-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {a p : Polynomial (Quaternion ℚ)}, ¬ (p.Monic → a ∣ p → IsUnit a.leadingCoeff) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-quaternion-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ {a p : Polynomial (Quaternion ℚ)}, ¬ (p.Monic → a ∣ p → IsUnit a.leadingCoeff) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-quaternion-c0|rw [orderOf_zero]; norm_num
example : ∃ {a p : Polynomial (Quaternion ℚ)}, ¬ (p.Monic → a ∣ p → IsUnit a.leadingCoeff) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-quaternion-c0|tauto
example : ∃ {a p : Polynomial (Quaternion ℚ)}, ¬ (p.Monic → a ∣ p → IsUnit a.leadingCoeff) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  tauto

-- TAG: TIER2-quaternion-c1|decide
example : ∃ {a p : Polynomial (Quaternion ℚ)}, ¬ (p.Monic → a ∣ p → IsUnit a.leadingCoeff) := by
  refine ⟨(Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  decide

-- TAG: TIER2-quaternion-c1|native_decide
example : ∃ {a p : Polynomial (Quaternion ℚ)}, ¬ (p.Monic → a ∣ p → IsUnit a.leadingCoeff) := by
  refine ⟨(Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  native_decide

-- TAG: TIER2-quaternion-c1|norm_num
example : ∃ {a p : Polynomial (Quaternion ℚ)}, ¬ (p.Monic → a ∣ p → IsUnit a.leadingCoeff) := by
  refine ⟨(Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  norm_num

-- TAG: TIER2-quaternion-c1|simp
example : ∃ {a p : Polynomial (Quaternion ℚ)}, ¬ (p.Monic → a ∣ p → IsUnit a.leadingCoeff) := by
  refine ⟨(Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  simp

-- TAG: TIER2-quaternion-c1|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {a p : Polynomial (Quaternion ℚ)}, ¬ (p.Monic → a ∣ p → IsUnit a.leadingCoeff) := by
  refine ⟨(Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-quaternion-c1|rw [Ideal.isPrime_iff]; tauto
example : ∃ {a p : Polynomial (Quaternion ℚ)}, ¬ (p.Monic → a ∣ p → IsUnit a.leadingCoeff) := by
  refine ⟨(Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-quaternion-c1|rw [orderOf_zero]; norm_num
example : ∃ {a p : Polynomial (Quaternion ℚ)}, ¬ (p.Monic → a ∣ p → IsUnit a.leadingCoeff) := by
  refine ⟨(Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-quaternion-c1|tauto
example : ∃ {a p : Polynomial (Quaternion ℚ)}, ¬ (p.Monic → a ∣ p → IsUnit a.leadingCoeff) := by
  refine ⟨(Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  tauto

-- TAG: TIER2-quaternion-c2|decide
example : ∃ {a p : Polynomial (Quaternion ℚ)}, ¬ (p.Monic → a ∣ p → IsUnit a.leadingCoeff) := by
  refine ⟨(Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  decide

-- TAG: TIER2-quaternion-c2|native_decide
example : ∃ {a p : Polynomial (Quaternion ℚ)}, ¬ (p.Monic → a ∣ p → IsUnit a.leadingCoeff) := by
  refine ⟨(Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  native_decide

-- TAG: TIER2-quaternion-c2|norm_num
example : ∃ {a p : Polynomial (Quaternion ℚ)}, ¬ (p.Monic → a ∣ p → IsUnit a.leadingCoeff) := by
  refine ⟨(Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  norm_num

-- TAG: TIER2-quaternion-c2|simp
example : ∃ {a p : Polynomial (Quaternion ℚ)}, ¬ (p.Monic → a ∣ p → IsUnit a.leadingCoeff) := by
  refine ⟨(Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  simp

-- TAG: TIER2-quaternion-c2|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {a p : Polynomial (Quaternion ℚ)}, ¬ (p.Monic → a ∣ p → IsUnit a.leadingCoeff) := by
  refine ⟨(Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-quaternion-c2|rw [Ideal.isPrime_iff]; tauto
example : ∃ {a p : Polynomial (Quaternion ℚ)}, ¬ (p.Monic → a ∣ p → IsUnit a.leadingCoeff) := by
  refine ⟨(Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-quaternion-c2|rw [orderOf_zero]; norm_num
example : ∃ {a p : Polynomial (Quaternion ℚ)}, ¬ (p.Monic → a ∣ p → IsUnit a.leadingCoeff) := by
  refine ⟨(Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-quaternion-c2|tauto
example : ∃ {a p : Polynomial (Quaternion ℚ)}, ¬ (p.Monic → a ∣ p → IsUnit a.leadingCoeff) := by
  refine ⟨(Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  tauto
