import Mathlib
open Polynomial
open scoped Quaternion

-- TAG: TIER1-EXACT
example : ∀ {S : Type v} {T : Type w} [inst : CommRing T] [NoZeroDivisors T] [inst_2 : CommRing S] [inst_3 : IsDomain S]
  [inst_4 : Algebra T S] [Module.IsTorsionFree T S] {a : T} (p : Polynomial T),
  a ≠ 0 → (Polynomial.C a * p).aroots S = p.aroots S := by
  exact?

-- TAG: TIER1-AESOP
example : ∀ {S : Type v} {T : Type w} [inst : CommRing T] [NoZeroDivisors T] [inst_2 : CommRing S] [inst_3 : IsDomain S]
  [inst_4 : Algebra T S] [Module.IsTorsionFree T S] {a : T} (p : Polynomial T),
  a ≠ 0 → (Polynomial.C a * p).aroots S = p.aroots S := by
  aesop

-- TAG: TIER2-quaternion-c0|decide
example : ∃ {a : T} (p : Polynomial T), ¬ (a ≠ 0 → (Polynomial.C a * p).aroots (Quaternion ℚ) = p.aroots (Quaternion ℚ)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  decide

-- TAG: TIER2-quaternion-c0|native_decide
example : ∃ {a : T} (p : Polynomial T), ¬ (a ≠ 0 → (Polynomial.C a * p).aroots (Quaternion ℚ) = p.aroots (Quaternion ℚ)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  native_decide

-- TAG: TIER2-quaternion-c0|norm_num
example : ∃ {a : T} (p : Polynomial T), ¬ (a ≠ 0 → (Polynomial.C a * p).aroots (Quaternion ℚ) = p.aroots (Quaternion ℚ)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  norm_num

-- TAG: TIER2-quaternion-c0|simp
example : ∃ {a : T} (p : Polynomial T), ¬ (a ≠ 0 → (Polynomial.C a * p).aroots (Quaternion ℚ) = p.aroots (Quaternion ℚ)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  simp

-- TAG: TIER2-quaternion-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {a : T} (p : Polynomial T), ¬ (a ≠ 0 → (Polynomial.C a * p).aroots (Quaternion ℚ) = p.aroots (Quaternion ℚ)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-quaternion-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ {a : T} (p : Polynomial T), ¬ (a ≠ 0 → (Polynomial.C a * p).aroots (Quaternion ℚ) = p.aroots (Quaternion ℚ)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-quaternion-c0|rw [orderOf_zero]; norm_num
example : ∃ {a : T} (p : Polynomial T), ¬ (a ≠ 0 → (Polynomial.C a * p).aroots (Quaternion ℚ) = p.aroots (Quaternion ℚ)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-quaternion-c0|tauto
example : ∃ {a : T} (p : Polynomial T), ¬ (a ≠ 0 → (Polynomial.C a * p).aroots (Quaternion ℚ) = p.aroots (Quaternion ℚ)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), ?_⟩
  tauto

-- TAG: TIER2-quaternion-c1|decide
example : ∃ {a : T} (p : Polynomial T), ¬ (a ≠ 0 → (Polynomial.C a * p).aroots (Quaternion ℚ) = p.aroots (Quaternion ℚ)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  decide

-- TAG: TIER2-quaternion-c1|native_decide
example : ∃ {a : T} (p : Polynomial T), ¬ (a ≠ 0 → (Polynomial.C a * p).aroots (Quaternion ℚ) = p.aroots (Quaternion ℚ)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  native_decide

-- TAG: TIER2-quaternion-c1|norm_num
example : ∃ {a : T} (p : Polynomial T), ¬ (a ≠ 0 → (Polynomial.C a * p).aroots (Quaternion ℚ) = p.aroots (Quaternion ℚ)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  norm_num

-- TAG: TIER2-quaternion-c1|simp
example : ∃ {a : T} (p : Polynomial T), ¬ (a ≠ 0 → (Polynomial.C a * p).aroots (Quaternion ℚ) = p.aroots (Quaternion ℚ)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  simp

-- TAG: TIER2-quaternion-c1|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {a : T} (p : Polynomial T), ¬ (a ≠ 0 → (Polynomial.C a * p).aroots (Quaternion ℚ) = p.aroots (Quaternion ℚ)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-quaternion-c1|rw [Ideal.isPrime_iff]; tauto
example : ∃ {a : T} (p : Polynomial T), ¬ (a ≠ 0 → (Polynomial.C a * p).aroots (Quaternion ℚ) = p.aroots (Quaternion ℚ)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-quaternion-c1|rw [orderOf_zero]; norm_num
example : ∃ {a : T} (p : Polynomial T), ¬ (a ≠ 0 → (Polynomial.C a * p).aroots (Quaternion ℚ) = p.aroots (Quaternion ℚ)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-quaternion-c1|tauto
example : ∃ {a : T} (p : Polynomial T), ¬ (a ≠ 0 → (Polynomial.C a * p).aroots (Quaternion ℚ) = p.aroots (Quaternion ℚ)) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  tauto
