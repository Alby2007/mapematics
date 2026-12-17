import Mathlib
open Polynomial
open scoped Quaternion

example : ¬ (IsCyclic ((Equiv.Perm (Fin 3)) × N) ↔ IsCyclic (Equiv.Perm (Fin 3)) ∧ IsCyclic N ∧ (Nat.card (Equiv.Perm (Fin 3))).Coprime (Nat.card N)) := by
  decide
