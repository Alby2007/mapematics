import Mathlib

-- probe 1: direct decide on non-cyclicity
example : ¬ IsCyclic (ZMod 8)ˣ := by decide
