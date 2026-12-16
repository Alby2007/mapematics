import Mathlib
-- Carmichael 561: x^561 = x for all x in ZMod 561 (Korselt: 561 = 3*11*17 squarefree,
-- and 2,10,16 all divide 560). Timing test for the universal decide.
example : ∀ x : ZMod 561, x^561 = x := by decide
