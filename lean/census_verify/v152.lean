import Mathlib
open Polynomial
open scoped Quaternion

example : ¬ (IsCyclic (PUnit × N) ↔ IsCyclic PUnit ∧ IsCyclic N ∧ (Nat.card PUnit).Coprime (Nat.card N)) := by
  decide
