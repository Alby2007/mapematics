import Mathlib
set_option maxErrors 1000000
open Polynomial
open scoped Quaternion

-- TAG: TIER1-EXACT
example : ∀ {R : Type u_4} [inst : Ring R] (I : Ideal R) [I.IsTwoSided], I.IsMaximal ↔ IsField (R ⧸ I) := by
  exact?

-- TAG: TIER1-AESOP
example : ∀ {R : Type u_4} [inst : Ring R] (I : Ideal R) [I.IsTwoSided], I.IsMaximal ↔ IsField (R ⧸ I) := by
  aesop

-- TAG: TIER2-zmod2-c0|decide
example : ∃ (I : Ideal (ZMod 2)), ¬ (I.IsMaximal ↔ IsField ((ZMod 2) ⧸ I)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨⊤, ?_⟩
  decide

-- TAG: TIER2-zmod2-c0|native_decide
example : ∃ (I : Ideal (ZMod 2)), ¬ (I.IsMaximal ↔ IsField ((ZMod 2) ⧸ I)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨⊤, ?_⟩
  native_decide

-- TAG: TIER2-zmod2-c0|norm_num
example : ∃ (I : Ideal (ZMod 2)), ¬ (I.IsMaximal ↔ IsField ((ZMod 2) ⧸ I)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨⊤, ?_⟩
  norm_num

-- TAG: TIER2-zmod2-c0|simp
example : ∃ (I : Ideal (ZMod 2)), ¬ (I.IsMaximal ↔ IsField ((ZMod 2) ⧸ I)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨⊤, ?_⟩
  simp

-- TAG: TIER2-zmod2-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ (I : Ideal (ZMod 2)), ¬ (I.IsMaximal ↔ IsField ((ZMod 2) ⧸ I)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨⊤, ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod2-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ (I : Ideal (ZMod 2)), ¬ (I.IsMaximal ↔ IsField ((ZMod 2) ⧸ I)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨⊤, ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod2-c0|rw [orderOf_zero]; norm_num
example : ∃ (I : Ideal (ZMod 2)), ¬ (I.IsMaximal ↔ IsField ((ZMod 2) ⧸ I)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨⊤, ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod2-c0|tauto
example : ∃ (I : Ideal (ZMod 2)), ¬ (I.IsMaximal ↔ IsField ((ZMod 2) ⧸ I)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨⊤, ?_⟩
  tauto

-- TAG: TIER2-zmod4-c0|decide
example : ∃ (I : Ideal (ZMod 4)), ¬ (I.IsMaximal ↔ IsField ((ZMod 4) ⧸ I)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨⊤, ?_⟩
  decide

-- TAG: TIER2-zmod4-c0|native_decide
example : ∃ (I : Ideal (ZMod 4)), ¬ (I.IsMaximal ↔ IsField ((ZMod 4) ⧸ I)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨⊤, ?_⟩
  native_decide

-- TAG: TIER2-zmod4-c0|norm_num
example : ∃ (I : Ideal (ZMod 4)), ¬ (I.IsMaximal ↔ IsField ((ZMod 4) ⧸ I)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨⊤, ?_⟩
  norm_num

-- TAG: TIER2-zmod4-c0|simp
example : ∃ (I : Ideal (ZMod 4)), ¬ (I.IsMaximal ↔ IsField ((ZMod 4) ⧸ I)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨⊤, ?_⟩
  simp

-- TAG: TIER2-zmod4-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ (I : Ideal (ZMod 4)), ¬ (I.IsMaximal ↔ IsField ((ZMod 4) ⧸ I)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨⊤, ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod4-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ (I : Ideal (ZMod 4)), ¬ (I.IsMaximal ↔ IsField ((ZMod 4) ⧸ I)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨⊤, ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod4-c0|rw [orderOf_zero]; norm_num
example : ∃ (I : Ideal (ZMod 4)), ¬ (I.IsMaximal ↔ IsField ((ZMod 4) ⧸ I)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨⊤, ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod4-c0|tauto
example : ∃ (I : Ideal (ZMod 4)), ¬ (I.IsMaximal ↔ IsField ((ZMod 4) ⧸ I)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨⊤, ?_⟩
  tauto

-- TAG: TIER2-trivialring-c0|decide
example : ∃ (I : Ideal PUnit), ¬ (I.IsMaximal ↔ IsField (PUnit ⧸ I)) := by
  refine ⟨⊤, ?_⟩
  decide

-- TAG: TIER2-trivialring-c0|native_decide
example : ∃ (I : Ideal PUnit), ¬ (I.IsMaximal ↔ IsField (PUnit ⧸ I)) := by
  refine ⟨⊤, ?_⟩
  native_decide

-- TAG: TIER2-trivialring-c0|norm_num
example : ∃ (I : Ideal PUnit), ¬ (I.IsMaximal ↔ IsField (PUnit ⧸ I)) := by
  refine ⟨⊤, ?_⟩
  norm_num

-- TAG: TIER2-trivialring-c0|simp
example : ∃ (I : Ideal PUnit), ¬ (I.IsMaximal ↔ IsField (PUnit ⧸ I)) := by
  refine ⟨⊤, ?_⟩
  simp

-- TAG: TIER2-trivialring-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ (I : Ideal PUnit), ¬ (I.IsMaximal ↔ IsField (PUnit ⧸ I)) := by
  refine ⟨⊤, ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-trivialring-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ (I : Ideal PUnit), ¬ (I.IsMaximal ↔ IsField (PUnit ⧸ I)) := by
  refine ⟨⊤, ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-trivialring-c0|rw [orderOf_zero]; norm_num
example : ∃ (I : Ideal PUnit), ¬ (I.IsMaximal ↔ IsField (PUnit ⧸ I)) := by
  refine ⟨⊤, ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-trivialring-c0|tauto
example : ∃ (I : Ideal PUnit), ¬ (I.IsMaximal ↔ IsField (PUnit ⧸ I)) := by
  refine ⟨⊤, ?_⟩
  tauto
