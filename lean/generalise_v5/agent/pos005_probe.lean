import Mathlib
open Polynomial

-- probe: can automation find the non-association directly?
example : ¬ Associated (Polynomial.X : Polynomial ℤ) (2 * Polynomial.X) := by
  exact?
