import Mathlib

open Matrix

-- can we decide concrete matrix arithmetic over ZMod 2?
example : (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 2)) * !![0, 0; 0, 1] = !![0, 0; 0, 1] := by
  decide

example : (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 2)) - !![0, 1; 0, 0] = !![0, 1; 0, 1] := by
  decide
