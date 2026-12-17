import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ {x : L}, ¬ (IsIntegral PUnit x → (minpoly PUnit x).natDegree ∣ Module.finrank PUnit L) := by
  refine ⟨PUnit.unit, ?_⟩
  decide
