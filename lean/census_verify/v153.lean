import Mathlib
open Polynomial
open scoped Quaternion

example : ¬ (IsCyclic (({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0}) × N) ↔ IsCyclic ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0}) ∧ IsCyclic N ∧ (Nat.card ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0})).Coprime (Nat.card N)) := by
  decide
