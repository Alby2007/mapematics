import Mathlib
open Polynomial
open scoped Quaternion

-- TAG: cal-2-xzz|rw [orderOf_zero]; decide
example : ∃ (x : (ZMod 4)), ¬ (orderOf x ∣ Nat.card (ZMod 4)) := by
  refine ⟨(Zero.zero : ZMod 4), ?_⟩
  rw [orderOf_zero]; decide

-- TAG: cal-2-xzz|rw [orderOf_zero]; norm_num
example : ∃ (x : (ZMod 4)), ¬ (orderOf x ∣ Nat.card (ZMod 4)) := by
  refine ⟨(Zero.zero : ZMod 4), ?_⟩
  rw [orderOf_zero]; norm_num

-- TAG: cal-2-xzz|rw [orderOf_zero]
example : ∃ (x : (ZMod 4)), ¬ (orderOf x ∣ Nat.card (ZMod 4)) := by
  refine ⟨(Zero.zero : ZMod 4), ?_⟩
  rw [orderOf_zero]

-- TAG: cal-2-xzz|norm_num [orderOf_zero]
example : ∃ (x : (ZMod 4)), ¬ (orderOf x ∣ Nat.card (ZMod 4)) := by
  refine ⟨(Zero.zero : ZMod 4), ?_⟩
  norm_num [orderOf_zero]

-- TAG: cal-2-xzz|simp [orderOf_zero]
example : ∃ (x : (ZMod 4)), ¬ (orderOf x ∣ Nat.card (ZMod 4)) := by
  refine ⟨(Zero.zero : ZMod 4), ?_⟩
  simp [orderOf_zero]

-- TAG: cal-2-xzz|show ¬ ((0 : ℕ) ∣ 4) from by decide
example : ∃ (x : (ZMod 4)), ¬ (orderOf x ∣ Nat.card (ZMod 4)) := by
  refine ⟨(Zero.zero : ZMod 4), ?_⟩
  show ¬ ((0 : ℕ) ∣ 4) from by decide

-- TAG: cal-5b|unfold Ideal.IsPrime; tauto
example : ∃ (I : Ideal (ZMod 2)), ¬ (NoZeroDivisors ((ZMod 2) ⧸ I) ↔ I.IsPrime) := by
  refine ⟨⊤, ?_⟩
  unfold Ideal.IsPrime; tauto

-- TAG: cal-5b|simp only [Ideal.IsPrime]; tauto
example : ∃ (I : Ideal (ZMod 2)), ¬ (NoZeroDivisors ((ZMod 2) ⧸ I) ↔ I.IsPrime) := by
  refine ⟨⊤, ?_⟩
  simp only [Ideal.IsPrime]; tauto

-- TAG: cal-5b|rw [iff_def]; tauto
example : ∃ (I : Ideal (ZMod 2)), ¬ (NoZeroDivisors ((ZMod 2) ⧸ I) ↔ I.IsPrime) := by
  refine ⟨⊤, ?_⟩
  rw [iff_def]; tauto

-- TAG: cal-5b|intro h; exact h.1 rfl
example : ∃ (I : Ideal (ZMod 2)), ¬ (NoZeroDivisors ((ZMod 2) ⧸ I) ↔ I.IsPrime) := by
  refine ⟨⊤, ?_⟩
  intro h; exact h.1 rfl

-- TAG: cal-5b|intro h; exact absurd h.2 (by exact fun hp => hp.1 rfl)
example : ∃ (I : Ideal (ZMod 2)), ¬ (NoZeroDivisors ((ZMod 2) ⧸ I) ↔ I.IsPrime) := by
  refine ⟨⊤, ?_⟩
  intro h; exact absurd h.2 (by exact fun hp => hp.1 rfl)

-- TAG: cal-5b|norm_num [Ideal.IsPrime]
example : ∃ (I : Ideal (ZMod 2)), ¬ (NoZeroDivisors ((ZMod 2) ⧸ I) ↔ I.IsPrime) := by
  refine ⟨⊤, ?_⟩
  norm_num [Ideal.IsPrime]

-- TAG: cal-1-zpowers|decide
example : ∃ (H : Subgroup (Equiv.Perm (Fin 3))), ¬ (H.Normal) := by
  refine ⟨Subgroup.zpowers (Equiv.swap 0 1), ?_⟩
  decide

-- TAG: cal-1-zpowers|norm_num
example : ∃ (H : Subgroup (Equiv.Perm (Fin 3))), ¬ (H.Normal) := by
  refine ⟨Subgroup.zpowers (Equiv.swap 0 1), ?_⟩
  norm_num

-- TAG: cal-1-zpowers|simp [Subgroup.Normal]
example : ∃ (H : Subgroup (Equiv.Perm (Fin 3))), ¬ (H.Normal) := by
  refine ⟨Subgroup.zpowers (Equiv.swap 0 1), ?_⟩
  simp [Subgroup.Normal]

-- TAG: cal-1-zpowers|aesop
example : ∃ (H : Subgroup (Equiv.Perm (Fin 3))), ¬ (H.Normal) := by
  refine ⟨Subgroup.zpowers (Equiv.swap 0 1), ?_⟩
  aesop
