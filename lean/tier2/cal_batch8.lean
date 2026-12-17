import Mathlib
open Polynomial
open scoped Quaternion

-- TAG: cal-2-x0p|haveI : Fact (1 < 4) := ⟨by no
example : ∃ (x : (ZMod 4)), ¬ (orderOf x ∣ Nat.card (ZMod 4)) := by
  refine ⟨(0 : ZMod 4), ?_⟩
  ; haveI : Fact (1 < 4) := ⟨by norm_num⟩; rw [orderOf_zero]; norm_num

-- TAG: cal-2-x0p|haveI : Fact (1 < 4) := ⟨by de
example : ∃ (x : (ZMod 4)), ¬ (orderOf x ∣ Nat.card (ZMod 4)) := by
  refine ⟨(0 : ZMod 4), ?_⟩
  ; haveI : Fact (1 < 4) := ⟨by decide⟩; rw [orderOf_zero]; norm_num

-- TAG: cal-2-x0p|haveI : Nontrivial (ZMod 4) :=
example : ∃ (x : (ZMod 4)), ¬ (orderOf x ∣ Nat.card (ZMod 4)) := by
  refine ⟨(0 : ZMod 4), ?_⟩
  ; haveI : Nontrivial (ZMod 4) := ZMod.nontrivial 4; rw [orderOf_zero]; norm_num

-- TAG: cal-2-x0p|haveI : Fact (1 < 4) := ⟨by no
example : ∃ (x : (ZMod 4)), ¬ (orderOf x ∣ Nat.card (ZMod 4)) := by
  refine ⟨(0 : ZMod 4), ?_⟩
  ; haveI : Fact (1 < 4) := ⟨by norm_num⟩; rw [orderOf_zero]; decide
