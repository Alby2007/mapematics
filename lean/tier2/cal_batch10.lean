import Mathlib
open Polynomial
open scoped Quaternion

-- TAG: cal-4fin|haveI : Fact (1 < 2) := ⟨by decide⟩; rw [not_imp]; refine ⟨by norm_num, ?_⟩; intro x; fin_cases x ⧘> simp_all [orderOf_zero, orderOf_one]
example : ∃ (p : ℕ), ¬ (p ∣ Nat.card (ZMod 2) → ∃ (x : (ZMod 2)), orderOf x = p) := by
  refine ⟨2, ?_⟩
  haveI : Fact (1 < 2) := ⟨by decide⟩; rw [not_imp]; refine ⟨by norm_num, ?_⟩; intro x; fin_cases x ⧘> simp_all [orderOf_zero, orderOf_one]

-- TAG: cal-4fin|haveI : Fact (1 < 2) := ⟨by decide⟩; rw [not_imp]; refine ⟨by norm_num, ?_⟩; intro x hx; fin_cases x ⧘> simp_all [orderOf_zero, orderOf_one]
example : ∃ (p : ℕ), ¬ (p ∣ Nat.card (ZMod 2) → ∃ (x : (ZMod 2)), orderOf x = p) := by
  refine ⟨2, ?_⟩
  haveI : Fact (1 < 2) := ⟨by decide⟩; rw [not_imp]; refine ⟨by norm_num, ?_⟩; intro x hx; fin_cases x ⧘> simp_all [orderOf_zero, orderOf_one]

-- TAG: cal-4fin|haveI : Fact (1 < 2) := ⟨by decide⟩; rw [not_imp]; refine ⟨by norm_num, ?_⟩; intro x; fin_cases x ⧘> norm_num [orderOf_zero, orderOf_one]
example : ∃ (p : ℕ), ¬ (p ∣ Nat.card (ZMod 2) → ∃ (x : (ZMod 2)), orderOf x = p) := by
  refine ⟨2, ?_⟩
  haveI : Fact (1 < 2) := ⟨by decide⟩; rw [not_imp]; refine ⟨by norm_num, ?_⟩; intro x; fin_cases x ⧘> norm_num [orderOf_zero, orderOf_one]

-- TAG: cal-4fin|haveI : Fact (1 < 2) := ⟨by decide⟩; rw [not_imp]; refine ⟨by norm_num, ?_⟩; intro x hx; fin_cases x ⧘> aesop
example : ∃ (p : ℕ), ¬ (p ∣ Nat.card (ZMod 2) → ∃ (x : (ZMod 2)), orderOf x = p) := by
  refine ⟨2, ?_⟩
  haveI : Fact (1 < 2) := ⟨by decide⟩; rw [not_imp]; refine ⟨by norm_num, ?_⟩; intro x hx; fin_cases x ⧘> aesop

-- TAG: cal-6-tf|rw [Set.ncard_eq_toFinset_card]; norm_num
example : ∃ (p : Polynomial (ZMod 8)), ¬ (p ≠ 0 → ({x | Polynomial.eval x p = 0}).Finite ∧ Set.ncard {x | Polynomial.eval x p = 0} ≤ p.natDegree) := by
  refine ⟨(Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  rw [Set.ncard_eq_toFinset_card]; norm_num

-- TAG: cal-6-tf|norm_num [Set.ncard_eq_toFinset_card]
example : ∃ (p : Polynomial (ZMod 8)), ¬ (p ≠ 0 → ({x | Polynomial.eval x p = 0}).Finite ∧ Set.ncard {x | Polynomial.eval x p = 0} ≤ p.natDegree) := by
  refine ⟨(Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  norm_num [Set.ncard_eq_toFinset_card]

-- TAG: cal-6-tf|simp only [Set.ncard_eq_toFinset_card]; decide
example : ∃ (p : Polynomial (ZMod 8)), ¬ (p ≠ 0 → ({x | Polynomial.eval x p = 0}).Finite ∧ Set.ncard {x | Polynomial.eval x p = 0} ≤ p.natDegree) := by
  refine ⟨(Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  simp only [Set.ncard_eq_toFinset_card]; decide

-- TAG: cal-6-tf|aesop
example : ∃ (p : Polynomial (ZMod 8)), ¬ (p ≠ 0 → ({x | Polynomial.eval x p = 0}).Finite ∧ Set.ncard {x | Polynomial.eval x p = 0} ≤ p.natDegree) := by
  refine ⟨(Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  aesop
