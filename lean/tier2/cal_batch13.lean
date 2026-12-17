import Mathlib
open Polynomial
open scoped Quaternion

-- TAG: cal-4tr|haveI : Fact (1 < 2) := ⟨by decide⟩; rw [not_imp]; refine ⟨by norm_num, ?_⟩; push_neg; intro x; fin_cases x <;> try rw [orderOf_zero] <;> try rw [orderOf_one] <;> norm_num
example : ∃ (p : ℕ), ¬ (p ∣ Nat.card (ZMod 2) → ∃ (x : (ZMod 2)), orderOf x = p) := by
  refine ⟨2, ?_⟩
  haveI : Fact (1 < 2) := ⟨by decide⟩; rw [not_imp]; refine ⟨by norm_num, ?_⟩; push_neg; intro x; fin_cases x <;> try rw [orderOf_zero] <;> try rw [orderOf_one] <;> norm_num

-- TAG: cal-4tr|haveI : Fact (1 < 2) := ⟨by decide⟩; rw [not_imp]; refine ⟨by norm_num, ?_⟩; push_neg; intro x; fin_cases x <;> first | (rw [orderOf_zero]; norm_num) | (rw [orderOf_one]; norm_num)
example : ∃ (p : ℕ), ¬ (p ∣ Nat.card (ZMod 2) → ∃ (x : (ZMod 2)), orderOf x = p) := by
  refine ⟨2, ?_⟩
  haveI : Fact (1 < 2) := ⟨by decide⟩; rw [not_imp]; refine ⟨by norm_num, ?_⟩; push_neg; intro x; fin_cases x <;> first | (rw [orderOf_zero]; norm_num) | (rw [orderOf_one]; norm_num)

-- TAG: cal-4tr|haveI : Fact (1 < 2) := ⟨by decide⟩; rw [not_imp]; refine ⟨by norm_num, ?_⟩; push_neg; intro x; fin_cases x <;> rw [orderOf_zero, orderOf_one] <;> norm_num
example : ∃ (p : ℕ), ¬ (p ∣ Nat.card (ZMod 2) → ∃ (x : (ZMod 2)), orderOf x = p) := by
  refine ⟨2, ?_⟩
  haveI : Fact (1 < 2) := ⟨by decide⟩; rw [not_imp]; refine ⟨by norm_num, ?_⟩; push_neg; intro x; fin_cases x <;> rw [orderOf_zero, orderOf_one] <;> norm_num
