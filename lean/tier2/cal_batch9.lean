import Mathlib
open Polynomial
open scoped Quaternion

-- TAG: cal-4gwzt|haveI : Fact (1 < 2) := ⟨by decide⟩; rw [not_imp]; refine ⟨by norm_num, ?_⟩; intro x hx; fin_cases x <;> simp_all [orderOf_zero, orderOf_one]
example : ∃ (p : ℕ), ¬ (p ∣ Nat.card (ZMod 2) → ∃ (x : (ZMod 2)), orderOf x = p) := by
  refine ⟨2, ?_⟩
  haveI : Fact (1 < 2) := ⟨by decide⟩; rw [not_imp]; refine ⟨by norm_num, ?_⟩; intro x hx; fin_cases x <;> simp_all [orderOf_zero, orderOf_one]

-- TAG: cal-4gwzt|haveI : Fact (1 < 2) := ⟨by decide⟩; norm_num
example : ∃ (p : ℕ), ¬ (p ∣ Nat.card (ZMod 2) → ∃ (x : (ZMod 2)), orderOf x = p) := by
  refine ⟨2, ?_⟩
  haveI : Fact (1 < 2) := ⟨by decide⟩; norm_num

-- TAG: cal-4gwzt|haveI : Fact (1 < 2) := ⟨by decide⟩; aesop
example : ∃ (p : ℕ), ¬ (p ∣ Nat.card (ZMod 2) → ∃ (x : (ZMod 2)), orderOf x = p) := by
  refine ⟨2, ?_⟩
  haveI : Fact (1 < 2) := ⟨by decide⟩; aesop

-- TAG: cal-4gwzt|haveI : Fact (1 < 2) := ⟨by decide⟩; rw [not_imp]; refine ⟨by norm_num, ?_⟩; aesop
example : ∃ (p : ℕ), ¬ (p ∣ Nat.card (ZMod 2) → ∃ (x : (ZMod 2)), orderOf x = p) := by
  refine ⟨2, ?_⟩
  haveI : Fact (1 < 2) := ⟨by decide⟩; rw [not_imp]; refine ⟨by norm_num, ?_⟩; aesop

-- TAG: cal-6-cheap|norm_num
example : ∃ (p : Polynomial (ZMod 8)), ¬ (p ≠ 0 → ({x | Polynomial.eval x p = 0}).Finite ∧ Set.ncard {x | Polynomial.eval x p = 0} ≤ p.natDegree) := by
  refine ⟨(Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  norm_num

-- TAG: cal-6-cheap|decide
example : ∃ (p : Polynomial (ZMod 8)), ¬ (p ≠ 0 → ({x | Polynomial.eval x p = 0}).Finite ∧ Set.ncard {x | Polynomial.eval x p = 0} ≤ p.natDegree) := by
  refine ⟨(Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  decide

-- TAG: cal-6-cheap|native_decide
example : ∃ (p : Polynomial (ZMod 8)), ¬ (p ≠ 0 → ({x | Polynomial.eval x p = 0}).Finite ∧ Set.ncard {x | Polynomial.eval x p = 0} ≤ p.natDegree) := by
  refine ⟨(Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  native_decide

-- TAG: cal-6-cheap|aesop
example : ∃ (p : Polynomial (ZMod 8)), ¬ (p ≠ 0 → ({x | Polynomial.eval x p = 0}).Finite ∧ Set.ncard {x | Polynomial.eval x p = 0} ≤ p.natDegree) := by
  refine ⟨(Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  aesop

-- TAG: cal-6-cheap|simp
example : ∃ (p : Polynomial (ZMod 8)), ¬ (p ≠ 0 → ({x | Polynomial.eval x p = 0}).Finite ∧ Set.ncard {x | Polynomial.eval x p = 0} ≤ p.natDegree) := by
  refine ⟨(Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  simp

-- TAG: cal-7-cheap|norm_num
example : ∃ (p : Polynomial (Quaternion ℚ)) (a : (Quaternion ℚ)), ¬ ((X - C a) ∣ (p - C (eval a p))) := by
  refine ⟨(Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), (⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  norm_num

-- TAG: cal-7-cheap|aesop
example : ∃ (p : Polynomial (Quaternion ℚ)) (a : (Quaternion ℚ)), ¬ ((X - C a) ∣ (p - C (eval a p))) := by
  refine ⟨(Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), (⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  aesop

-- TAG: cal-7-cheap|simp
example : ∃ (p : Polynomial (Quaternion ℚ)) (a : (Quaternion ℚ)), ¬ ((X - C a) ∣ (p - C (eval a p))) := by
  refine ⟨(Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), (⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  simp

-- TAG: cal-7-cheap|decide
example : ∃ (p : Polynomial (Quaternion ℚ)) (a : (Quaternion ℚ)), ¬ ((X - C a) ∣ (p - C (eval a p))) := by
  refine ⟨(Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), (⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  decide
