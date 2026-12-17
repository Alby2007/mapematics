import Mathlib

-- exact cal-4 shape: probe p=2 on the repaired gwz statement
example : ∃ (p : ℕ), ¬ (p ∣ Nat.card (ZMod 2) → ∃ (x : ZMod 2), orderOf x = p) := by
  refine ⟨2, ?_⟩
  haveI : Fact (1 < 2) := ⟨by decide⟩
  rw [not_imp]
  refine ⟨by norm_num, ?_⟩
  push_neg
  intro x
  fin_cases x <;> simp only [ZMod.natCast_self, Fin.zero_eta, Fin.mk_one] <;> try rw [orderOf_zero] <;> try rw [orderOf_one] <;> norm_num

-- variant: rw inside simp_all form
example : ∃ (p : ℕ), ¬ (p ∣ Nat.card (ZMod 2) → ∃ (x : ZMod 2), orderOf x = p) := by
  refine ⟨2, ?_⟩
  haveI : Fact (1 < 2) := ⟨by decide⟩
  rw [not_imp]
  refine ⟨by norm_num, ?_⟩
  push_neg
  intro x
  fin_cases x <;> first | (rw [orderOf_zero]; norm_num) | (rw [orderOf_one]; norm_num)
