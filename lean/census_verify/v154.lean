import Mathlib
open Polynomial
open scoped Quaternion

example : ¬ (IsCyclic ((ZMod 2 × ZMod 2) × N) ↔ IsCyclic (ZMod 2 × ZMod 2) ∧ IsCyclic N ∧ (Nat.card (ZMod 2 × ZMod 2)).Coprime (Nat.card N)) := by
  decide
