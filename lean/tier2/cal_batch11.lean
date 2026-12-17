import Mathlib
open Polynomial
open scoped Quaternion

-- TAG: cal-4fx|haveI : Fact (1 < 2) := ⟨by decide⟩; rw [not_imp]; refine ⟨by norm_num, ?_⟩; intro x hx; fin_cases x <;> simp_all [orderOf_zero, orderOf_one]
example : ∃ (p : ℕ), ¬ (p ∣ Nat.card (ZMod 2) → ∃ (x : (ZMod 2)), orderOf x = p) := by
  refine ⟨2, ?_⟩
  haveI : Fact (1 < 2) := ⟨by decide⟩; rw [not_imp]; refine ⟨by norm_num, ?_⟩; intro x hx; fin_cases x <;> simp_all [orderOf_zero, orderOf_one]

-- TAG: cal-4fx|haveI : Fact (1 < 2) := ⟨by decide⟩; rw [not_imp]; refine ⟨by norm_num, ?_⟩; intro x; fin_cases x <;> norm_num [orderOf_zero, orderOf_one]
example : ∃ (p : ℕ), ¬ (p ∣ Nat.card (ZMod 2) → ∃ (x : (ZMod 2)), orderOf x = p) := by
  refine ⟨2, ?_⟩
  haveI : Fact (1 < 2) := ⟨by decide⟩; rw [not_imp]; refine ⟨by norm_num, ?_⟩; intro x; fin_cases x <;> norm_num [orderOf_zero, orderOf_one]

-- TAG: cal-4fx|haveI : Fact (1 < 2) := ⟨by decide⟩; rw [not_imp]; refine ⟨by norm_num, ?_⟩; intro x hx; fin_cases x <;> norm_num [orderOf_zero, orderOf_one]
example : ∃ (p : ℕ), ¬ (p ∣ Nat.card (ZMod 2) → ∃ (x : (ZMod 2)), orderOf x = p) := by
  refine ⟨2, ?_⟩
  haveI : Fact (1 < 2) := ⟨by decide⟩; rw [not_imp]; refine ⟨by norm_num, ?_⟩; intro x hx; fin_cases x <;> norm_num [orderOf_zero, orderOf_one]
