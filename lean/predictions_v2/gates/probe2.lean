import Mathlib

example {R : Type*} [Ring R] (I : Ideal R) : Ring (R ⧸ I) := inferInstance
