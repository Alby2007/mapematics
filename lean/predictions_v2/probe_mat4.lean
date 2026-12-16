import Mathlib

open Matrix

-- python says (y-z)(a-z) = !![0,1;1,1] * !![0,1;0,1] = !![0,1;0,0]
example : (!![0, 1; 1, 1] : Matrix (Fin 2) (Fin 2) (ZMod 2)) * !![0, 1; 0, 1] = !![0, 1; 0, 0] := by decide
