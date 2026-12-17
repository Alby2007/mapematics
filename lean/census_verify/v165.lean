import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ {x : (Matrix (Fin 2) (Fin 2) (ZMod 2))}, ¬ (orderOf x ∣ Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
  refine ⟨(0 : Matrix (Fin 2) (Fin 2) (ZMod 2)), ?_⟩
  decide
