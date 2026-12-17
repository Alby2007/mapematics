import Mathlib
open Polynomial
open scoped Quaternion

example : ¬ (IsCyclic ((ℕ∞) × N) ↔ IsCyclic (ℕ∞) ∧ IsCyclic N ∧ (Nat.card (ℕ∞)).Coprime (Nat.card N)) := by
  decide
