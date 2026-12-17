import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ {x : B}, ¬ (IsIntegral PUnit x → Irreducible (minpoly PUnit x)) := by
  refine ⟨PUnit.unit, ?_⟩
  decide
