import Mathlib
open Polynomial
open scoped Quaternion

-- TAG: cal-1-subgroup-normal|decide
example : ¬ (∀ (H : Subgroup (Equiv.Perm (Fin 3))), H.Normal) := by
  decide

-- TAG: cal-1-subgroup-normal|native_decide
example : ¬ (∀ (H : Subgroup (Equiv.Perm (Fin 3))), H.Normal) := by
  native_decide

-- TAG: cal-1-subgroup-normal|norm_num
example : ¬ (∀ (H : Subgroup (Equiv.Perm (Fin 3))), H.Normal) := by
  norm_num

-- TAG: cal-1-subgroup-normal|simp
example : ¬ (∀ (H : Subgroup (Equiv.Perm (Fin 3))), H.Normal) := by
  simp

-- TAG: cal-1-subgroup-normal|aesop
example : ¬ (∀ (H : Subgroup (Equiv.Perm (Fin 3))), H.Normal) := by
  aesop

-- TAG: cal-1-subgroup-normal|tauto
example : ¬ (∀ (H : Subgroup (Equiv.Perm (Fin 3))), H.Normal) := by
  tauto

-- TAG: cal-1-subgroup-normal|simp [orderOf_zero]
example : ¬ (∀ (H : Subgroup (Equiv.Perm (Fin 3))), H.Normal) := by
  simp [orderOf_zero]

-- TAG: cal-1-subgroup-normal|norm_num [orderOf_zero]
example : ¬ (∀ (H : Subgroup (Equiv.Perm (Fin 3))), H.Normal) := by
  norm_num [orderOf_zero]

-- TAG: cal-1-subgroup-normal|simp_all [orderOf_zero, orderOf_one]
example : ¬ (∀ (H : Subgroup (Equiv.Perm (Fin 3))), H.Normal) := by
  simp_all [orderOf_zero, orderOf_one]

-- TAG: cal-2-orderOf-dvd-card|decide
example : ¬ (∀ (x : (ZMod 4)), orderOf x ∣ Nat.card (ZMod 4)) := by
  decide

-- TAG: cal-2-orderOf-dvd-card|native_decide
example : ¬ (∀ (x : (ZMod 4)), orderOf x ∣ Nat.card (ZMod 4)) := by
  native_decide

-- TAG: cal-2-orderOf-dvd-card|norm_num
example : ¬ (∀ (x : (ZMod 4)), orderOf x ∣ Nat.card (ZMod 4)) := by
  norm_num

-- TAG: cal-2-orderOf-dvd-card|simp
example : ¬ (∀ (x : (ZMod 4)), orderOf x ∣ Nat.card (ZMod 4)) := by
  simp

-- TAG: cal-2-orderOf-dvd-card|aesop
example : ¬ (∀ (x : (ZMod 4)), orderOf x ∣ Nat.card (ZMod 4)) := by
  aesop

-- TAG: cal-2-orderOf-dvd-card|tauto
example : ¬ (∀ (x : (ZMod 4)), orderOf x ∣ Nat.card (ZMod 4)) := by
  tauto

-- TAG: cal-2-orderOf-dvd-card|simp [orderOf_zero]
example : ¬ (∀ (x : (ZMod 4)), orderOf x ∣ Nat.card (ZMod 4)) := by
  simp [orderOf_zero]

-- TAG: cal-2-orderOf-dvd-card|norm_num [orderOf_zero]
example : ¬ (∀ (x : (ZMod 4)), orderOf x ∣ Nat.card (ZMod 4)) := by
  norm_num [orderOf_zero]

-- TAG: cal-2-orderOf-dvd-card|simp_all [orderOf_zero, orderOf_one]
example : ¬ (∀ (x : (ZMod 4)), orderOf x ∣ Nat.card (ZMod 4)) := by
  simp_all [orderOf_zero, orderOf_one]

-- TAG: cal-2-orderOf-dvd-card|norm_num [orderOf_eq_zero_iff']
example : ¬ (∀ (x : (ZMod 4)), orderOf x ∣ Nat.card (ZMod 4)) := by
  norm_num [orderOf_eq_zero_iff']

-- TAG: cal-2-orderOf-dvd-card|simp [orderOf_eq_zero_iff']
example : ¬ (∀ (x : (ZMod 4)), orderOf x ∣ Nat.card (ZMod 4)) := by
  simp [orderOf_eq_zero_iff']

-- TAG: cal-2-orderOf-dvd-card-x2|decide
example : ∃ (x : (ZMod 4)), ¬ (orderOf x ∣ Nat.card (ZMod 4)) := by
  refine ⟨(2 : ZMod 4), ?_⟩
  decide

-- TAG: cal-2-orderOf-dvd-card-x2|native_decide
example : ∃ (x : (ZMod 4)), ¬ (orderOf x ∣ Nat.card (ZMod 4)) := by
  refine ⟨(2 : ZMod 4), ?_⟩
  native_decide

-- TAG: cal-2-orderOf-dvd-card-x2|norm_num
example : ∃ (x : (ZMod 4)), ¬ (orderOf x ∣ Nat.card (ZMod 4)) := by
  refine ⟨(2 : ZMod 4), ?_⟩
  norm_num

-- TAG: cal-2-orderOf-dvd-card-x2|simp
example : ∃ (x : (ZMod 4)), ¬ (orderOf x ∣ Nat.card (ZMod 4)) := by
  refine ⟨(2 : ZMod 4), ?_⟩
  simp

-- TAG: cal-2-orderOf-dvd-card-x2|aesop
example : ∃ (x : (ZMod 4)), ¬ (orderOf x ∣ Nat.card (ZMod 4)) := by
  refine ⟨(2 : ZMod 4), ?_⟩
  aesop

-- TAG: cal-2-orderOf-dvd-card-x2|tauto
example : ∃ (x : (ZMod 4)), ¬ (orderOf x ∣ Nat.card (ZMod 4)) := by
  refine ⟨(2 : ZMod 4), ?_⟩
  tauto

-- TAG: cal-2-orderOf-dvd-card-x2|simp [orderOf_zero]
example : ∃ (x : (ZMod 4)), ¬ (orderOf x ∣ Nat.card (ZMod 4)) := by
  refine ⟨(2 : ZMod 4), ?_⟩
  simp [orderOf_zero]

-- TAG: cal-2-orderOf-dvd-card-x2|norm_num [orderOf_zero]
example : ∃ (x : (ZMod 4)), ¬ (orderOf x ∣ Nat.card (ZMod 4)) := by
  refine ⟨(2 : ZMod 4), ?_⟩
  norm_num [orderOf_zero]

-- TAG: cal-2-orderOf-dvd-card-x2|simp_all [orderOf_zero, orderOf_one]
example : ∃ (x : (ZMod 4)), ¬ (orderOf x ∣ Nat.card (ZMod 4)) := by
  refine ⟨(2 : ZMod 4), ?_⟩
  simp_all [orderOf_zero, orderOf_one]

-- TAG: cal-2-orderOf-dvd-card-x2|norm_num [orderOf_eq_zero_iff']
example : ∃ (x : (ZMod 4)), ¬ (orderOf x ∣ Nat.card (ZMod 4)) := by
  refine ⟨(2 : ZMod 4), ?_⟩
  norm_num [orderOf_eq_zero_iff']

-- TAG: cal-2-orderOf-dvd-card-x2|simp [orderOf_eq_zero_iff']
example : ∃ (x : (ZMod 4)), ¬ (orderOf x ∣ Nat.card (ZMod 4)) := by
  refine ⟨(2 : ZMod 4), ?_⟩
  simp [orderOf_eq_zero_iff']

-- TAG: cal-2-orderOf-dvd-card-x0|decide
example : ∃ (x : (ZMod 4)), ¬ (orderOf x ∣ Nat.card (ZMod 4)) := by
  refine ⟨(0 : ZMod 4), ?_⟩
  decide

-- TAG: cal-2-orderOf-dvd-card-x0|native_decide
example : ∃ (x : (ZMod 4)), ¬ (orderOf x ∣ Nat.card (ZMod 4)) := by
  refine ⟨(0 : ZMod 4), ?_⟩
  native_decide

-- TAG: cal-2-orderOf-dvd-card-x0|norm_num
example : ∃ (x : (ZMod 4)), ¬ (orderOf x ∣ Nat.card (ZMod 4)) := by
  refine ⟨(0 : ZMod 4), ?_⟩
  norm_num

-- TAG: cal-2-orderOf-dvd-card-x0|simp
example : ∃ (x : (ZMod 4)), ¬ (orderOf x ∣ Nat.card (ZMod 4)) := by
  refine ⟨(0 : ZMod 4), ?_⟩
  simp

-- TAG: cal-2-orderOf-dvd-card-x0|aesop
example : ∃ (x : (ZMod 4)), ¬ (orderOf x ∣ Nat.card (ZMod 4)) := by
  refine ⟨(0 : ZMod 4), ?_⟩
  aesop

-- TAG: cal-2-orderOf-dvd-card-x0|tauto
example : ∃ (x : (ZMod 4)), ¬ (orderOf x ∣ Nat.card (ZMod 4)) := by
  refine ⟨(0 : ZMod 4), ?_⟩
  tauto

-- TAG: cal-2-orderOf-dvd-card-x0|simp [orderOf_zero]
example : ∃ (x : (ZMod 4)), ¬ (orderOf x ∣ Nat.card (ZMod 4)) := by
  refine ⟨(0 : ZMod 4), ?_⟩
  simp [orderOf_zero]

-- TAG: cal-2-orderOf-dvd-card-x0|norm_num [orderOf_zero]
example : ∃ (x : (ZMod 4)), ¬ (orderOf x ∣ Nat.card (ZMod 4)) := by
  refine ⟨(0 : ZMod 4), ?_⟩
  norm_num [orderOf_zero]

-- TAG: cal-2-orderOf-dvd-card-x0|simp_all [orderOf_zero, orderOf_one]
example : ∃ (x : (ZMod 4)), ¬ (orderOf x ∣ Nat.card (ZMod 4)) := by
  refine ⟨(0 : ZMod 4), ?_⟩
  simp_all [orderOf_zero, orderOf_one]

-- TAG: cal-2-orderOf-dvd-card-x0|norm_num [orderOf_eq_zero_iff']
example : ∃ (x : (ZMod 4)), ¬ (orderOf x ∣ Nat.card (ZMod 4)) := by
  refine ⟨(0 : ZMod 4), ?_⟩
  norm_num [orderOf_eq_zero_iff']

-- TAG: cal-2-orderOf-dvd-card-x0|simp [orderOf_eq_zero_iff']
example : ∃ (x : (ZMod 4)), ¬ (orderOf x ∣ Nat.card (ZMod 4)) := by
  refine ⟨(0 : ZMod 4), ?_⟩
  simp [orderOf_eq_zero_iff']

-- TAG: cal-3-isOfFinOrder|decide
example : ∃ (x : (Multiplicative ℕ)), ¬ (IsOfFinOrder x) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  decide

-- TAG: cal-3-isOfFinOrder|native_decide
example : ∃ (x : (Multiplicative ℕ)), ¬ (IsOfFinOrder x) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  native_decide

-- TAG: cal-3-isOfFinOrder|norm_num
example : ∃ (x : (Multiplicative ℕ)), ¬ (IsOfFinOrder x) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  norm_num

-- TAG: cal-3-isOfFinOrder|simp
example : ∃ (x : (Multiplicative ℕ)), ¬ (IsOfFinOrder x) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  simp

-- TAG: cal-3-isOfFinOrder|aesop
example : ∃ (x : (Multiplicative ℕ)), ¬ (IsOfFinOrder x) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  aesop

-- TAG: cal-3-isOfFinOrder|tauto
example : ∃ (x : (Multiplicative ℕ)), ¬ (IsOfFinOrder x) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  tauto

-- TAG: cal-3-isOfFinOrder|simp [orderOf_zero]
example : ∃ (x : (Multiplicative ℕ)), ¬ (IsOfFinOrder x) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  simp [orderOf_zero]

-- TAG: cal-3-isOfFinOrder|norm_num [orderOf_zero]
example : ∃ (x : (Multiplicative ℕ)), ¬ (IsOfFinOrder x) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  norm_num [orderOf_zero]

-- TAG: cal-3-isOfFinOrder|simp_all [orderOf_zero, orderOf_one]
example : ∃ (x : (Multiplicative ℕ)), ¬ (IsOfFinOrder x) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  simp_all [orderOf_zero, orderOf_one]

-- TAG: cal-3-isOfFinOrder|simp [isOfFinOrder_iff_pow_eq_one]
example : ∃ (x : (Multiplicative ℕ)), ¬ (IsOfFinOrder x) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]

-- TAG: cal-3-isOfFinOrder|simp [orderOf_eq_zero_iff']
example : ∃ (x : (Multiplicative ℕ)), ¬ (IsOfFinOrder x) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  simp [orderOf_eq_zero_iff']

-- TAG: cal-4-cauchy|decide
example : ∃ (p : ℕ), ¬ (p ∣ Nat.card (ZMod 2) → ∃ x, orderOf x = p) := by
  refine ⟨2, ?_⟩
  decide

-- TAG: cal-4-cauchy|native_decide
example : ∃ (p : ℕ), ¬ (p ∣ Nat.card (ZMod 2) → ∃ x, orderOf x = p) := by
  refine ⟨2, ?_⟩
  native_decide

-- TAG: cal-4-cauchy|norm_num
example : ∃ (p : ℕ), ¬ (p ∣ Nat.card (ZMod 2) → ∃ x, orderOf x = p) := by
  refine ⟨2, ?_⟩
  norm_num

-- TAG: cal-4-cauchy|simp
example : ∃ (p : ℕ), ¬ (p ∣ Nat.card (ZMod 2) → ∃ x, orderOf x = p) := by
  refine ⟨2, ?_⟩
  simp

-- TAG: cal-4-cauchy|aesop
example : ∃ (p : ℕ), ¬ (p ∣ Nat.card (ZMod 2) → ∃ x, orderOf x = p) := by
  refine ⟨2, ?_⟩
  aesop

-- TAG: cal-4-cauchy|tauto
example : ∃ (p : ℕ), ¬ (p ∣ Nat.card (ZMod 2) → ∃ x, orderOf x = p) := by
  refine ⟨2, ?_⟩
  tauto

-- TAG: cal-4-cauchy|simp [orderOf_zero]
example : ∃ (p : ℕ), ¬ (p ∣ Nat.card (ZMod 2) → ∃ x, orderOf x = p) := by
  refine ⟨2, ?_⟩
  simp [orderOf_zero]

-- TAG: cal-4-cauchy|norm_num [orderOf_zero]
example : ∃ (p : ℕ), ¬ (p ∣ Nat.card (ZMod 2) → ∃ x, orderOf x = p) := by
  refine ⟨2, ?_⟩
  norm_num [orderOf_zero]

-- TAG: cal-4-cauchy|simp_all [orderOf_zero, orderOf_one]
example : ∃ (p : ℕ), ¬ (p ∣ Nat.card (ZMod 2) → ∃ x, orderOf x = p) := by
  refine ⟨2, ?_⟩
  simp_all [orderOf_zero, orderOf_one]

-- TAG: cal-5-isdomain-iff-prime|decide
example : ∃ (I : Ideal (ZMod 2)), ¬ (NoZeroDivisors ((ZMod 2) ⧸ I) ↔ I.IsPrime) := by
  refine ⟨⊤, ?_⟩
  decide

-- TAG: cal-5-isdomain-iff-prime|native_decide
example : ∃ (I : Ideal (ZMod 2)), ¬ (NoZeroDivisors ((ZMod 2) ⧸ I) ↔ I.IsPrime) := by
  refine ⟨⊤, ?_⟩
  native_decide

-- TAG: cal-5-isdomain-iff-prime|norm_num
example : ∃ (I : Ideal (ZMod 2)), ¬ (NoZeroDivisors ((ZMod 2) ⧸ I) ↔ I.IsPrime) := by
  refine ⟨⊤, ?_⟩
  norm_num

-- TAG: cal-5-isdomain-iff-prime|simp
example : ∃ (I : Ideal (ZMod 2)), ¬ (NoZeroDivisors ((ZMod 2) ⧸ I) ↔ I.IsPrime) := by
  refine ⟨⊤, ?_⟩
  simp

-- TAG: cal-5-isdomain-iff-prime|aesop
example : ∃ (I : Ideal (ZMod 2)), ¬ (NoZeroDivisors ((ZMod 2) ⧸ I) ↔ I.IsPrime) := by
  refine ⟨⊤, ?_⟩
  aesop

-- TAG: cal-5-isdomain-iff-prime|tauto
example : ∃ (I : Ideal (ZMod 2)), ¬ (NoZeroDivisors ((ZMod 2) ⧸ I) ↔ I.IsPrime) := by
  refine ⟨⊤, ?_⟩
  tauto

-- TAG: cal-5-isdomain-iff-prime|simp [orderOf_zero]
example : ∃ (I : Ideal (ZMod 2)), ¬ (NoZeroDivisors ((ZMod 2) ⧸ I) ↔ I.IsPrime) := by
  refine ⟨⊤, ?_⟩
  simp [orderOf_zero]

-- TAG: cal-5-isdomain-iff-prime|norm_num [orderOf_zero]
example : ∃ (I : Ideal (ZMod 2)), ¬ (NoZeroDivisors ((ZMod 2) ⧸ I) ↔ I.IsPrime) := by
  refine ⟨⊤, ?_⟩
  norm_num [orderOf_zero]

-- TAG: cal-5-isdomain-iff-prime|simp_all [orderOf_zero, orderOf_one]
example : ∃ (I : Ideal (ZMod 2)), ¬ (NoZeroDivisors ((ZMod 2) ⧸ I) ↔ I.IsPrime) := by
  refine ⟨⊤, ?_⟩
  simp_all [orderOf_zero, orderOf_one]

-- TAG: cal-5-isdomain-iff-prime|simp [Ideal.IsPrime]
example : ∃ (I : Ideal (ZMod 2)), ¬ (NoZeroDivisors ((ZMod 2) ⧸ I) ↔ I.IsPrime) := by
  refine ⟨⊤, ?_⟩
  simp [Ideal.IsPrime]

-- TAG: cal-6-card-roots|decide
example : ∃ (p : Polynomial (ZMod 8)), ¬ (p ≠ 0 → ({x | Polynomial.eval x p = 0}).Finite ∧ Set.ncard {x | Polynomial.eval x p = 0} ≤ p.natDegree) := by
  refine ⟨(Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  decide

-- TAG: cal-6-card-roots|native_decide
example : ∃ (p : Polynomial (ZMod 8)), ¬ (p ≠ 0 → ({x | Polynomial.eval x p = 0}).Finite ∧ Set.ncard {x | Polynomial.eval x p = 0} ≤ p.natDegree) := by
  refine ⟨(Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  native_decide

-- TAG: cal-6-card-roots|norm_num
example : ∃ (p : Polynomial (ZMod 8)), ¬ (p ≠ 0 → ({x | Polynomial.eval x p = 0}).Finite ∧ Set.ncard {x | Polynomial.eval x p = 0} ≤ p.natDegree) := by
  refine ⟨(Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  norm_num

-- TAG: cal-6-card-roots|simp
example : ∃ (p : Polynomial (ZMod 8)), ¬ (p ≠ 0 → ({x | Polynomial.eval x p = 0}).Finite ∧ Set.ncard {x | Polynomial.eval x p = 0} ≤ p.natDegree) := by
  refine ⟨(Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  simp

-- TAG: cal-6-card-roots|aesop
example : ∃ (p : Polynomial (ZMod 8)), ¬ (p ≠ 0 → ({x | Polynomial.eval x p = 0}).Finite ∧ Set.ncard {x | Polynomial.eval x p = 0} ≤ p.natDegree) := by
  refine ⟨(Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  aesop

-- TAG: cal-6-card-roots|tauto
example : ∃ (p : Polynomial (ZMod 8)), ¬ (p ≠ 0 → ({x | Polynomial.eval x p = 0}).Finite ∧ Set.ncard {x | Polynomial.eval x p = 0} ≤ p.natDegree) := by
  refine ⟨(Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  tauto

-- TAG: cal-6-card-roots|simp [orderOf_zero]
example : ∃ (p : Polynomial (ZMod 8)), ¬ (p ≠ 0 → ({x | Polynomial.eval x p = 0}).Finite ∧ Set.ncard {x | Polynomial.eval x p = 0} ≤ p.natDegree) := by
  refine ⟨(Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  simp [orderOf_zero]

-- TAG: cal-6-card-roots|norm_num [orderOf_zero]
example : ∃ (p : Polynomial (ZMod 8)), ¬ (p ≠ 0 → ({x | Polynomial.eval x p = 0}).Finite ∧ Set.ncard {x | Polynomial.eval x p = 0} ≤ p.natDegree) := by
  refine ⟨(Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  norm_num [orderOf_zero]

-- TAG: cal-6-card-roots|simp_all [orderOf_zero, orderOf_one]
example : ∃ (p : Polynomial (ZMod 8)), ¬ (p ≠ 0 → ({x | Polynomial.eval x p = 0}).Finite ∧ Set.ncard {x | Polynomial.eval x p = 0} ≤ p.natDegree) := by
  refine ⟨(Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  simp_all [orderOf_zero, orderOf_one]

-- TAG: cal-7-xsubc-quaternion|decide
example : ∃ (p : Polynomial (Quaternion ℚ)) (a : (Quaternion ℚ)), ¬ ((X - C a) ∣ (p - C (eval a p))) := by
  refine ⟨(Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), (⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  decide

-- TAG: cal-7-xsubc-quaternion|native_decide
example : ∃ (p : Polynomial (Quaternion ℚ)) (a : (Quaternion ℚ)), ¬ ((X - C a) ∣ (p - C (eval a p))) := by
  refine ⟨(Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), (⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  native_decide

-- TAG: cal-7-xsubc-quaternion|norm_num
example : ∃ (p : Polynomial (Quaternion ℚ)) (a : (Quaternion ℚ)), ¬ ((X - C a) ∣ (p - C (eval a p))) := by
  refine ⟨(Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), (⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  norm_num

-- TAG: cal-7-xsubc-quaternion|simp
example : ∃ (p : Polynomial (Quaternion ℚ)) (a : (Quaternion ℚ)), ¬ ((X - C a) ∣ (p - C (eval a p))) := by
  refine ⟨(Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), (⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  simp

-- TAG: cal-7-xsubc-quaternion|aesop
example : ∃ (p : Polynomial (Quaternion ℚ)) (a : (Quaternion ℚ)), ¬ ((X - C a) ∣ (p - C (eval a p))) := by
  refine ⟨(Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), (⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  aesop

-- TAG: cal-7-xsubc-quaternion|tauto
example : ∃ (p : Polynomial (Quaternion ℚ)) (a : (Quaternion ℚ)), ¬ ((X - C a) ∣ (p - C (eval a p))) := by
  refine ⟨(Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), (⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  tauto

-- TAG: cal-7-xsubc-quaternion|simp [orderOf_zero]
example : ∃ (p : Polynomial (Quaternion ℚ)) (a : (Quaternion ℚ)), ¬ ((X - C a) ∣ (p - C (eval a p))) := by
  refine ⟨(Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), (⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  simp [orderOf_zero]

-- TAG: cal-7-xsubc-quaternion|norm_num [orderOf_zero]
example : ∃ (p : Polynomial (Quaternion ℚ)) (a : (Quaternion ℚ)), ¬ ((X - C a) ∣ (p - C (eval a p))) := by
  refine ⟨(Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), (⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  norm_num [orderOf_zero]

-- TAG: cal-7-xsubc-quaternion|simp_all [orderOf_zero, orderOf_one]
example : ∃ (p : Polynomial (Quaternion ℚ)) (a : (Quaternion ℚ)), ¬ ((X - C a) ∣ (p - C (eval a p))) := by
  refine ⟨(Polynomial.C (⟨0, 1, 0, 0⟩ : Quaternion ℚ) * Polynomial.X), (⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  simp_all [orderOf_zero, orderOf_one]

-- TAG: cal-4-cauchy-gwz|decide
example : ∃ (p : ℕ), ¬ (p ∣ Nat.card (ZMod 2) → ∃ x, orderOf x = p) := by
  refine ⟨2, ?_⟩
  decide

-- TAG: cal-4-cauchy-gwz|native_decide
example : ∃ (p : ℕ), ¬ (p ∣ Nat.card (ZMod 2) → ∃ x, orderOf x = p) := by
  refine ⟨2, ?_⟩
  native_decide

-- TAG: cal-4-cauchy-gwz|norm_num
example : ∃ (p : ℕ), ¬ (p ∣ Nat.card (ZMod 2) → ∃ x, orderOf x = p) := by
  refine ⟨2, ?_⟩
  norm_num

-- TAG: cal-4-cauchy-gwz|simp
example : ∃ (p : ℕ), ¬ (p ∣ Nat.card (ZMod 2) → ∃ x, orderOf x = p) := by
  refine ⟨2, ?_⟩
  simp

-- TAG: cal-4-cauchy-gwz|aesop
example : ∃ (p : ℕ), ¬ (p ∣ Nat.card (ZMod 2) → ∃ x, orderOf x = p) := by
  refine ⟨2, ?_⟩
  aesop

-- TAG: cal-4-cauchy-gwz|tauto
example : ∃ (p : ℕ), ¬ (p ∣ Nat.card (ZMod 2) → ∃ x, orderOf x = p) := by
  refine ⟨2, ?_⟩
  tauto

-- TAG: cal-4-cauchy-gwz|simp [orderOf_zero]
example : ∃ (p : ℕ), ¬ (p ∣ Nat.card (ZMod 2) → ∃ x, orderOf x = p) := by
  refine ⟨2, ?_⟩
  simp [orderOf_zero]

-- TAG: cal-4-cauchy-gwz|norm_num [orderOf_zero]
example : ∃ (p : ℕ), ¬ (p ∣ Nat.card (ZMod 2) → ∃ x, orderOf x = p) := by
  refine ⟨2, ?_⟩
  norm_num [orderOf_zero]

-- TAG: cal-4-cauchy-gwz|simp_all [orderOf_zero, orderOf_one]
example : ∃ (p : ℕ), ¬ (p ∣ Nat.card (ZMod 2) → ∃ x, orderOf x = p) := by
  refine ⟨2, ?_⟩
  simp_all [orderOf_zero, orderOf_one]
