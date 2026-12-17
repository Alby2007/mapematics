import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ {x : L}, ¬ (IsIntegral (Matrix (Fin 2) (Fin 2) (ZMod 2)) x → (minpoly (Matrix (Fin 2) (Fin 2) (ZMod 2)) x).natDegree ∣ Module.finrank (Matrix (Fin 2) (Fin 2) (ZMod 2)) L) := by
  refine ⟨(0 : Matrix (Fin 2) (Fin 2) (ZMod 2)), ?_⟩
  decide
