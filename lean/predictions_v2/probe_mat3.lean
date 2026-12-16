import Mathlib

open Matrix

-- test the exact inequality form
example : (!![0, 0; 0, 1] - !![0, 1; 0, 0]) * (!![0, 0; 0, 1] - !![0, 1; 0, 0]) ≠
     (!![0, 0; 1, 1] - !![0, 1; 0, 0]) * (!![0, 0; 0, 1] - !![0, 1; 0, 0]) := by
  decide
