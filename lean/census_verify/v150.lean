import Mathlib
open Polynomial
open scoped Quaternion

example : ¬ (IsCyclic ((Quaternion ℚ) × N) ↔ IsCyclic (Quaternion ℚ) ∧ IsCyclic N ∧ (Nat.card (Quaternion ℚ)).Coprime (Nat.card N)) := by
  decide
