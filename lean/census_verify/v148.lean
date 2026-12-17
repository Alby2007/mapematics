import Mathlib
open Polynomial
open scoped Quaternion

example : ¬ (IsCyclic ((Multiplicative ℕ) × N) ↔ IsCyclic (Multiplicative ℕ) ∧ IsCyclic N ∧ (Nat.card (Multiplicative ℕ)).Coprime (Nat.card N)) := by
  decide
