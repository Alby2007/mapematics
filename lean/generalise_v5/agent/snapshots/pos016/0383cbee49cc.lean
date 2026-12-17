import Mathlib

-- pos16 engagement: probing the trivial-ring model.
-- Candidate refutation: R = trivial ring as a Q-algebra. All frozen hypotheses hold:
--   NoZeroDivisors vacuously; IsPrimitiveRoot μ 1 for μ = 1 = 0; cyclotomic 1 Q = X-1 irreducible.
-- But minpoly K μ in trivial algebra: every polynomial annihilates, ideal is ⊤, minpoly = 1 ≠ X-1.
-- If instances construct: refutation. Otherwise fall back to domain-recovery proof.

-- probe: the zero ring as a type with instances
example : Subsingleton (PUnit) := inferInstance
