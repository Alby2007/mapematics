import Mathlib
open Polynomial
open scoped Quaternion

-- TAG: TIER1-EXACT
example : ∀ {G : Type u_3} [inst : DivisionMonoid G] {a b c : G}, a = b * c⁻¹ ↔ a * c = b := by
  exact?

-- TAG: TIER1-AESOP
example : ∀ {G : Type u_3} [inst : DivisionMonoid G] {a b c : G}, a = b * c⁻¹ ↔ a * c = b := by
  aesop

-- TAG: TIER2-quaternion-c0|decide
example : ∃ {a b c : (Quaternion ℚ)}, ¬ (a = b * c⁻¹ ↔ a * c = b) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  decide

-- TAG: TIER2-quaternion-c0|native_decide
example : ∃ {a b c : (Quaternion ℚ)}, ¬ (a = b * c⁻¹ ↔ a * c = b) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  native_decide

-- TAG: TIER2-quaternion-c0|norm_num
example : ∃ {a b c : (Quaternion ℚ)}, ¬ (a = b * c⁻¹ ↔ a * c = b) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  norm_num

-- TAG: TIER2-quaternion-c0|simp
example : ∃ {a b c : (Quaternion ℚ)}, ¬ (a = b * c⁻¹ ↔ a * c = b) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  simp

-- TAG: TIER2-quaternion-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {a b c : (Quaternion ℚ)}, ¬ (a = b * c⁻¹ ↔ a * c = b) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-quaternion-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ {a b c : (Quaternion ℚ)}, ¬ (a = b * c⁻¹ ↔ a * c = b) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-quaternion-c0|rw [orderOf_zero]; norm_num
example : ∃ {a b c : (Quaternion ℚ)}, ¬ (a = b * c⁻¹ ↔ a * c = b) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-quaternion-c0|tauto
example : ∃ {a b c : (Quaternion ℚ)}, ¬ (a = b * c⁻¹ ↔ a * c = b) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  tauto
