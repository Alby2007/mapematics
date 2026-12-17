import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ {x : B}, ¬ (IsIntegral (Matrix (Fin 2) (Fin 2) (ZMod 2)) x → Irreducible (minpoly (Matrix (Fin 2) (Fin 2) (ZMod 2)) x)) := by
  refine ⟨(0 : Matrix (Fin 2) (Fin 2) (ZMod 2)), ?_⟩
  decide
