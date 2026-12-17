import Mathlib
open Polynomial
-- probe E: Eisenstein on the shifted polynomial (X+1)^2+1 = X^2+2X+2
example : Irreducible (X^2 + 2*X + 2 : Polynomial ℤ) := by
  exact?
