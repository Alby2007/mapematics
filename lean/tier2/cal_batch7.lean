import Mathlib
open Polynomial
open scoped Quaternion

-- TAG: cal-2-x0e|rw [orderOf_zero (ZMod 4)]; norm_num
example : ∃ (x : (ZMod 4)), ¬ (orderOf x ∣ Nat.card (ZMod 4)) := by
  refine ⟨(0 : ZMod 4), ?_⟩
  rw [orderOf_zero (ZMod 4)]; norm_num

-- TAG: cal-2-x0e|rw [orderOf_zero (ZMod 4)]; decide
example : ∃ (x : (ZMod 4)), ¬ (orderOf x ∣ Nat.card (ZMod 4)) := by
  refine ⟨(0 : ZMod 4), ?_⟩
  rw [orderOf_zero (ZMod 4)]; decide

-- TAG: cal-2-x0e|simp only [orderOf_zero (ZMod 4)]; norm_num
example : ∃ (x : (ZMod 4)), ¬ (orderOf x ∣ Nat.card (ZMod 4)) := by
  refine ⟨(0 : ZMod 4), ?_⟩
  simp only [orderOf_zero (ZMod 4)]; norm_num

-- TAG: cal-2-x0e|have hz : orderOf (0 : ZMod 4) = 0 := orderOf_zero (ZMod 4); rw [hz]; norm_num
example : ∃ (x : (ZMod 4)), ¬ (orderOf x ∣ Nat.card (ZMod 4)) := by
  refine ⟨(0 : ZMod 4), ?_⟩
  have hz : orderOf (0 : ZMod 4) = 0 := orderOf_zero (ZMod 4); rw [hz]; norm_num

-- TAG: cal-2-x0e|norm_num [orderOf_zero (ZMod 4)]
example : ∃ (x : (ZMod 4)), ¬ (orderOf x ∣ Nat.card (ZMod 4)) := by
  refine ⟨(0 : ZMod 4), ?_⟩
  norm_num [orderOf_zero (ZMod 4)]

-- TAG: cal-2-x0e|simp [orderOf_zero (ZMod 4)]
example : ∃ (x : (ZMod 4)), ¬ (orderOf x ∣ Nat.card (ZMod 4)) := by
  refine ⟨(0 : ZMod 4), ?_⟩
  simp [orderOf_zero (ZMod 4)]
