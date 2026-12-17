import Mathlib
open Polynomial
open scoped Quaternion

-- TAG: cal-2-x0num|rw [orderOf_zero]; norm_num
example : ∃ (x : (ZMod 4)), ¬ (orderOf x ∣ Nat.card (ZMod 4)) := by
  refine ⟨(0 : ZMod 4), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: cal-2-x0num|rw [orderOf_zero]; decide
example : ∃ (x : (ZMod 4)), ¬ (orderOf x ∣ Nat.card (ZMod 4)) := by
  refine ⟨(0 : ZMod 4), ?_⟩
  rw [orderOf_zero]; decide

-- TAG: cal-2-x0num|rw [orderOf_zero]; simp
example : ∃ (x : (ZMod 4)), ¬ (orderOf x ∣ Nat.card (ZMod 4)) := by
  refine ⟨(0 : ZMod 4), ?_⟩
  rw [orderOf_zero]; simp

-- TAG: cal-2-x0num|rw [orderOf_zero]; norm_num [Nat.card]
example : ∃ (x : (ZMod 4)), ¬ (orderOf x ∣ Nat.card (ZMod 4)) := by
  refine ⟨(0 : ZMod 4), ?_⟩
  rw [orderOf_zero]; norm_num [Nat.card]

-- TAG: cal-5c|rw [Ideal.isPrime_iff]; aesop
example : ∃ (I : Ideal (ZMod 2)), ¬ (NoZeroDivisors ((ZMod 2) ⧸ I) ↔ I.IsPrime) := by
  refine ⟨⊤, ?_⟩
  rw [Ideal.isPrime_iff]; aesop

-- TAG: cal-5c|simp only [Ideal.isPrime_iff]; aesop
example : ∃ (I : Ideal (ZMod 2)), ¬ (NoZeroDivisors ((ZMod 2) ⧸ I) ↔ I.IsPrime) := by
  refine ⟨⊤, ?_⟩
  simp only [Ideal.isPrime_iff]; aesop

-- TAG: cal-5c|intro h; exact (h.mp inferInstance).1 rfl
example : ∃ (I : Ideal (ZMod 2)), ¬ (NoZeroDivisors ((ZMod 2) ⧸ I) ↔ I.IsPrime) := by
  refine ⟨⊤, ?_⟩
  intro h; exact (h.mp inferInstance).1 rfl

-- TAG: cal-5c|rw [Ideal.isPrime_iff]; simp only [top_ne_top, false_and]; aesop
example : ∃ (I : Ideal (ZMod 2)), ¬ (NoZeroDivisors ((ZMod 2) ⧸ I) ↔ I.IsPrime) := by
  refine ⟨⊤, ?_⟩
  rw [Ideal.isPrime_iff]; simp only [top_ne_top, false_and]; aesop

-- TAG: cal-5c|rw [Ideal.isPrime_iff]; tauto
example : ∃ (I : Ideal (ZMod 2)), ¬ (NoZeroDivisors ((ZMod 2) ⧸ I) ↔ I.IsPrime) := by
  refine ⟨⊤, ?_⟩
  rw [Ideal.isPrime_iff]; tauto
