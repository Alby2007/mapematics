import Mathlib
open Polynomial
open scoped Quaternion

example : ¬ (IsCyclic ((Multiplicative ℤ) × N) ↔ IsCyclic (Multiplicative ℤ) ∧ IsCyclic N ∧ (Nat.card (Multiplicative ℤ)).Coprime (Nat.card N)) := by
  decide
