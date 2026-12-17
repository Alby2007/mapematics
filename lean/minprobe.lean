import Mathlib
open Matrix
example : (1 : ZMod 2) * 0 + 1 * 0 = 0 := by decide
example : ((![![0, 1], ![0, 0]] : Matrix (Fin 2) (Fin 2) (ZMod 2)) * ![![0, 1], ![0, 0]]) = 0 := by decide
