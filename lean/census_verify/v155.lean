import Mathlib
open Polynomial
open scoped Quaternion

example : ¬ (IsCyclic ((ZMod 8) × N) ↔ IsCyclic (ZMod 8) ∧ IsCyclic N ∧ (Nat.card (ZMod 8)).Coprime (Nat.card N)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  native_decide
