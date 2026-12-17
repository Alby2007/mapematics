import Mathlib

-- TAG: cal-1-subgroup-normal|decide
example : ¬ (∀ (H : Subgroup (Equiv.Perm (Fin 3))), H.Normal) := by
  decide

-- TAG: cal-2-orderOf-dvd-card|decide
example : ¬ (∀ (x : (ZMod 4)), orderOf x ∣ Nat.card (ZMod 4)) := by
  decide

-- TAG: cal-3-isOfFinOrder|decide
example : ∃ (x : (Multiplicative ℕ)), ¬ (IsOfFinOrder x) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  decide

-- TAG: cal-4-cauchy|decide
example : ∃ (p : ℕ) [Fact (Nat.Prime p)], ¬ (p ∣ Nat.card (ZMod 2) → ∃ x, orderOf x = p) := by
  refine ⟨2, _, ?_⟩
  decide

-- TAG: cal-5-isdomain-iff-prime|decide
example : ∃ (I : Ideal (ZMod 2)) [inst_1 : I.IsTwoSided], ¬ (NoZeroDivisors ((ZMod 2) ⧸ I) ↔ I.IsPrime) := by
  refine ⟨⊤, _, ?_⟩
  decide

-- TAG: cal-6-card-roots|decide
example : ∃ (p : Polynomial (ZMod 8)), ¬ (p ≠ 0 → ({x | Polynomial.eval x p = 0}).Finite ∧ Set.ncard {x | Polynomial.eval x p = 0} ≤ p.natDegree) := by
  refine ⟨(X ^ 2 - 1), ?_⟩
  decide

-- TAG: cal-7-xsubc-quaternion|decide
example : ∃ (p : Polynomial (Quaternion ℚ)) (a : (Quaternion ℚ)), ¬ ((X - C a) ∣ (p - C (eval a p))) := by
  refine ⟨(C Quaternion.i * X), Quaternion.j, ?_⟩
  decide
