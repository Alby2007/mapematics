import Mathlib
open Polynomial
open scoped Quaternion

-- TAG: TIER1-EXACT
example : ∀ {R : Type u_2} [inst : CommRing R] {ι : Type u_3} {I : ι → Ideal R}, Pairwise (Function.onFun IsCoprime I) → ∀ (x : ι → R), ∃ r, ∀ (i : ι), r - x i ∈ I i := by
  exact?

-- TAG: TIER1-AESOP
example : ∀ {R : Type u_2} [inst : CommRing R] {ι : Type u_3} {I : ι → Ideal R}, Pairwise (Function.onFun IsCoprime I) → ∀ (x : ι → R), ∃ r, ∀ (i : ι), r - x i ∈ I i := by
  aesop

-- TAG: TIER2-zmod2-c0|decide
example : ∃ {I : ι → Ideal (ZMod 2)}, ¬ (Pairwise (Function.onFun IsCoprime I) → ∀ (x : ι → (ZMod 2)), ∃ r, ∀ (i : ι), r - x i ∈ I i) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨⊤, ?_⟩
  decide

-- TAG: TIER2-zmod2-c0|native_decide
example : ∃ {I : ι → Ideal (ZMod 2)}, ¬ (Pairwise (Function.onFun IsCoprime I) → ∀ (x : ι → (ZMod 2)), ∃ r, ∀ (i : ι), r - x i ∈ I i) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨⊤, ?_⟩
  native_decide

-- TAG: TIER2-zmod2-c0|norm_num
example : ∃ {I : ι → Ideal (ZMod 2)}, ¬ (Pairwise (Function.onFun IsCoprime I) → ∀ (x : ι → (ZMod 2)), ∃ r, ∀ (i : ι), r - x i ∈ I i) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨⊤, ?_⟩
  norm_num

-- TAG: TIER2-zmod2-c0|simp
example : ∃ {I : ι → Ideal (ZMod 2)}, ¬ (Pairwise (Function.onFun IsCoprime I) → ∀ (x : ι → (ZMod 2)), ∃ r, ∀ (i : ι), r - x i ∈ I i) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨⊤, ?_⟩
  simp

-- TAG: TIER2-zmod2-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {I : ι → Ideal (ZMod 2)}, ¬ (Pairwise (Function.onFun IsCoprime I) → ∀ (x : ι → (ZMod 2)), ∃ r, ∀ (i : ι), r - x i ∈ I i) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨⊤, ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod2-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ {I : ι → Ideal (ZMod 2)}, ¬ (Pairwise (Function.onFun IsCoprime I) → ∀ (x : ι → (ZMod 2)), ∃ r, ∀ (i : ι), r - x i ∈ I i) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨⊤, ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod2-c0|rw [orderOf_zero]; norm_num
example : ∃ {I : ι → Ideal (ZMod 2)}, ¬ (Pairwise (Function.onFun IsCoprime I) → ∀ (x : ι → (ZMod 2)), ∃ r, ∀ (i : ι), r - x i ∈ I i) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨⊤, ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod2-c0|tauto
example : ∃ {I : ι → Ideal (ZMod 2)}, ¬ (Pairwise (Function.onFun IsCoprime I) → ∀ (x : ι → (ZMod 2)), ∃ r, ∀ (i : ι), r - x i ∈ I i) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨⊤, ?_⟩
  tauto

-- TAG: TIER2-zmod4-c0|decide
example : ∃ {I : ι → Ideal (ZMod 4)}, ¬ (Pairwise (Function.onFun IsCoprime I) → ∀ (x : ι → (ZMod 4)), ∃ r, ∀ (i : ι), r - x i ∈ I i) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨⊤, ?_⟩
  decide

-- TAG: TIER2-zmod4-c0|native_decide
example : ∃ {I : ι → Ideal (ZMod 4)}, ¬ (Pairwise (Function.onFun IsCoprime I) → ∀ (x : ι → (ZMod 4)), ∃ r, ∀ (i : ι), r - x i ∈ I i) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨⊤, ?_⟩
  native_decide

-- TAG: TIER2-zmod4-c0|norm_num
example : ∃ {I : ι → Ideal (ZMod 4)}, ¬ (Pairwise (Function.onFun IsCoprime I) → ∀ (x : ι → (ZMod 4)), ∃ r, ∀ (i : ι), r - x i ∈ I i) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨⊤, ?_⟩
  norm_num

-- TAG: TIER2-zmod4-c0|simp
example : ∃ {I : ι → Ideal (ZMod 4)}, ¬ (Pairwise (Function.onFun IsCoprime I) → ∀ (x : ι → (ZMod 4)), ∃ r, ∀ (i : ι), r - x i ∈ I i) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨⊤, ?_⟩
  simp

-- TAG: TIER2-zmod4-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {I : ι → Ideal (ZMod 4)}, ¬ (Pairwise (Function.onFun IsCoprime I) → ∀ (x : ι → (ZMod 4)), ∃ r, ∀ (i : ι), r - x i ∈ I i) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨⊤, ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-zmod4-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ {I : ι → Ideal (ZMod 4)}, ¬ (Pairwise (Function.onFun IsCoprime I) → ∀ (x : ι → (ZMod 4)), ∃ r, ∀ (i : ι), r - x i ∈ I i) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨⊤, ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-zmod4-c0|rw [orderOf_zero]; norm_num
example : ∃ {I : ι → Ideal (ZMod 4)}, ¬ (Pairwise (Function.onFun IsCoprime I) → ∀ (x : ι → (ZMod 4)), ∃ r, ∀ (i : ι), r - x i ∈ I i) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨⊤, ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-zmod4-c0|tauto
example : ∃ {I : ι → Ideal (ZMod 4)}, ¬ (Pairwise (Function.onFun IsCoprime I) → ∀ (x : ι → (ZMod 4)), ∃ r, ∀ (i : ι), r - x i ∈ I i) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨⊤, ?_⟩
  tauto

-- TAG: TIER2-trivialring-c0|decide
example : ∃ {I : ι → Ideal PUnit}, ¬ (Pairwise (Function.onFun IsCoprime I) → ∀ (x : ι → PUnit), ∃ r, ∀ (i : ι), r - x i ∈ I i) := by
  refine ⟨⊤, ?_⟩
  decide

-- TAG: TIER2-trivialring-c0|native_decide
example : ∃ {I : ι → Ideal PUnit}, ¬ (Pairwise (Function.onFun IsCoprime I) → ∀ (x : ι → PUnit), ∃ r, ∀ (i : ι), r - x i ∈ I i) := by
  refine ⟨⊤, ?_⟩
  native_decide

-- TAG: TIER2-trivialring-c0|norm_num
example : ∃ {I : ι → Ideal PUnit}, ¬ (Pairwise (Function.onFun IsCoprime I) → ∀ (x : ι → PUnit), ∃ r, ∀ (i : ι), r - x i ∈ I i) := by
  refine ⟨⊤, ?_⟩
  norm_num

-- TAG: TIER2-trivialring-c0|simp
example : ∃ {I : ι → Ideal PUnit}, ¬ (Pairwise (Function.onFun IsCoprime I) → ∀ (x : ι → PUnit), ∃ r, ∀ (i : ι), r - x i ∈ I i) := by
  refine ⟨⊤, ?_⟩
  simp

-- TAG: TIER2-trivialring-c0|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ {I : ι → Ideal PUnit}, ¬ (Pairwise (Function.onFun IsCoprime I) → ∀ (x : ι → PUnit), ∃ r, ∀ (i : ι), r - x i ∈ I i) := by
  refine ⟨⊤, ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: TIER2-trivialring-c0|rw [Ideal.isPrime_iff]; tauto
example : ∃ {I : ι → Ideal PUnit}, ¬ (Pairwise (Function.onFun IsCoprime I) → ∀ (x : ι → PUnit), ∃ r, ∀ (i : ι), r - x i ∈ I i) := by
  refine ⟨⊤, ?_⟩
  rw [Ideal.isPrime_iff]; tauto

-- TAG: TIER2-trivialring-c0|rw [orderOf_zero]; norm_num
example : ∃ {I : ι → Ideal PUnit}, ¬ (Pairwise (Function.onFun IsCoprime I) → ∀ (x : ι → PUnit), ∃ r, ∀ (i : ι), r - x i ∈ I i) := by
  refine ⟨⊤, ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: TIER2-trivialring-c0|tauto
example : ∃ {I : ι → Ideal PUnit}, ¬ (Pairwise (Function.onFun IsCoprime I) → ∀ (x : ι → PUnit), ∃ r, ∀ (i : ι), r - x i ∈ I i) := by
  refine ⟨⊤, ?_⟩
  tauto
