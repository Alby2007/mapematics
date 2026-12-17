import Mathlib
open Polynomial
open scoped Quaternion

-- TAG: cal-1-subgroup-normal|decide
example : ¬ (∀ (H : Subgroup (Equiv.Perm (Fin 3))), H.Normal) := by
  decide

-- TAG: cal-1-subgroup-normal|native_decide
example : ¬ (∀ (H : Subgroup (Equiv.Perm (Fin 3))), H.Normal) := by
  native_decide

-- TAG: cal-2-orderOf-dvd-card|decide
example : ¬ (∀ (x : (ZMod 4)), orderOf x ∣ Nat.card (ZMod 4)) := by
  decide

-- TAG: cal-2-orderOf-dvd-card|native_decide
example : ¬ (∀ (x : (ZMod 4)), orderOf x ∣ Nat.card (ZMod 4)) := by
  native_decide

-- TAG: cal-3-isOfFinOrder|decide
example : ∃ (x : (Multiplicative ℕ)), ¬ (IsOfFinOrder x) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  decide

-- TAG: cal-3-isOfFinOrder|native_decide
example : ∃ (x : (Multiplicative ℕ)), ¬ (IsOfFinOrder x) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  native_decide

-- TAG: cal-4-cauchy|decide
example : ∃ (p : ℕ) [Fact (Nat.Prime p)], ¬ (p ∣ Nat.card (ZMod 2) → ∃ x, orderOf x = p) := by
  refine ⟨2, _, ?_⟩
  decide

-- TAG: cal-4-cauchy|native_decide
example : ∃ (p : ℕ) [Fact (Nat.Prime p)], ¬ (p ∣ Nat.card (ZMod 2) → ∃ x, orderOf x = p) := by
  refine ⟨2, _, ?_⟩
  native_decide

-- TAG: cal-5-isdomain-iff-prime|decide
example : ∃ (I : Ideal (ZMod 2)) [inst_1 : I.IsTwoSided], ¬ (NoZeroDivisors ((ZMod 2) ⧸ I) ↔ I.IsPrime) := by
  refine ⟨⊤, _, ?_⟩
  decide

-- TAG: cal-5-isdomain-iff-prime|native_decide
example : ∃ (I : Ideal (ZMod 2)) [inst_1 : I.IsTwoSided], ¬ (NoZeroDivisors ((ZMod 2) ⧸ I) ↔ I.IsPrime) := by
  refine ⟨⊤, _, ?_⟩
  native_decide

-- TAG: cal-6-card-roots|decide
example : ∃ (p : Polynomial (ZMod 8)), ¬ (p ≠ 0 → ({x | Polynomial.eval x p = 0}).Finite ∧ Set.ncard {x | Polynomial.eval x p = 0} ≤ p.natDegree) := by
  refine ⟨(X ^ 2 - 1), ?_⟩
  decide

-- TAG: cal-6-card-roots|native_decide
example : ∃ (p : Polynomial (ZMod 8)), ¬ (p ≠ 0 → ({x | Polynomial.eval x p = 0}).Finite ∧ Set.ncard {x | Polynomial.eval x p = 0} ≤ p.natDegree) := by
  refine ⟨(X ^ 2 - 1), ?_⟩
  native_decide

-- TAG: cal-7-xsubc-quaternion|decide
example : ∃ (p : Polynomial (Quaternion ℚ)) (a : (Quaternion ℚ)), ¬ ((X - C a) ∣ (p - C (eval a p))) := by
  refine ⟨(C Quaternion.i * X), Quaternion.j, ?_⟩
  decide

-- TAG: cal-7-xsubc-quaternion|native_decide
example : ∃ (p : Polynomial (Quaternion ℚ)) (a : (Quaternion ℚ)), ¬ ((X - C a) ∣ (p - C (eval a p))) := by
  refine ⟨(C Quaternion.i * X), Quaternion.j, ?_⟩
  native_decide

-- TAG: cal-2-var-zmod3|decide
example : ¬ (∀ (x : (ZMod 3)), orderOf x ∣ Nat.card (ZMod 3)) := by
  decide

-- TAG: cal-2-var-zmod3|native_decide
example : ¬ (∀ (x : (ZMod 3)), orderOf x ∣ Nat.card (ZMod 3)) := by
  native_decide
