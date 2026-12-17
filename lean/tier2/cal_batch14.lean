import Mathlib
open Polynomial
open scoped Quaternion

-- TAG: cal-4ds|haveI : Fact (1 < 2) := ⟨by decide⟩; rw [not_imp]; refine ⟨by norm_num, ?_⟩; push_neg; intro x; fin_cases x <;> dsimp only <;> try rw [orderOf_zero] <;> try rw [orderOf_one] <;> norm_num
example : ∃ (p : ℕ), ¬ (p ∣ Nat.card (ZMod 2) → ∃ (x : (ZMod 2)), orderOf x = p) := by
  refine ⟨2, ?_⟩
  haveI : Fact (1 < 2) := ⟨by decide⟩; rw [not_imp]; refine ⟨by norm_num, ?_⟩; push_neg; intro x; fin_cases x <;> dsimp only <;> try rw [orderOf_zero] <;> try rw [orderOf_one] <;> norm_num

-- TAG: cal-4ds|haveI : Fact (1 < 2) := ⟨by decide⟩; rw [not_imp]; refine ⟨by norm_num, ?_⟩; push_neg; intro x; fin_cases x <;> simp only [ZMod.natCast_self, Fin.zero_eta, Fin.mk_one] <;> try rw [orderOf_zero] <;> try rw [orderOf_one] <;> norm_num
example : ∃ (p : ℕ), ¬ (p ∣ Nat.card (ZMod 2) → ∃ (x : (ZMod 2)), orderOf x = p) := by
  refine ⟨2, ?_⟩
  haveI : Fact (1 < 2) := ⟨by decide⟩; rw [not_imp]; refine ⟨by norm_num, ?_⟩; push_neg; intro x; fin_cases x <;> simp only [ZMod.natCast_self, Fin.zero_eta, Fin.mk_one] <;> try rw [orderOf_zero] <;> try rw [orderOf_one] <;> norm_num

-- TAG: cal-4ds|haveI : Fact (1 < 2) := ⟨by decide⟩; rw [not_imp]; refine ⟨by norm_num, ?_⟩; push_neg; intro x; fin_cases x <;> change ¬orderOf 0 = 2; rw [orderOf_zero]; norm_num
example : ∃ (p : ℕ), ¬ (p ∣ Nat.card (ZMod 2) → ∃ (x : (ZMod 2)), orderOf x = p) := by
  refine ⟨2, ?_⟩
  haveI : Fact (1 < 2) := ⟨by decide⟩; rw [not_imp]; refine ⟨by norm_num, ?_⟩; push_neg; intro x; fin_cases x <;> change ¬orderOf 0 = 2; rw [orderOf_zero]; norm_num
