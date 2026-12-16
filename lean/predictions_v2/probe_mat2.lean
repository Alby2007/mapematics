import Mathlib

open Matrix

-- isolate: what is (e22 - e12) in ZMod 2?
example : (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 2)) - !![0, 1; 0, 0] = !![0, 1; 0, 1] := by decide
-- and its square?
example : (!![0, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 2)) * !![0, 1; 0, 1] = !![0, 1; 0, 1] := by decide
-- combined as in the proof?
example : (!![0, 0; 0, 1] - !![0, 1; 0, 0]) * (!![0, 0; 0, 1] - !![0, 1; 0, 0]) =
    (!![0, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 2)) := by decide
