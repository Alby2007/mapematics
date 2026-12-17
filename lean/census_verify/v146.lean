import Mathlib
open Polynomial
open scoped Quaternion

example : ¬ (IsCyclic ((Matrix (Fin 2) (Fin 2) (ZMod 2)) × N) ↔ IsCyclic (Matrix (Fin 2) (Fin 2) (ZMod 2)) ∧ IsCyclic N ∧ (Nat.card (Matrix (Fin 2) (Fin 2) (ZMod 2))).Coprime (Nat.card N)) := by
  decide
