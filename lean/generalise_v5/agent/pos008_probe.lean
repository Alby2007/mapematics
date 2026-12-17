import Mathlib
-- probe: what instances exist for Nat as a semiring?
example : NoZeroDivisors ℕ := inferInstance
-- can we even get IsPrincipalIdealRing on Nat?
noncomputable def probe : IsPrincipalIdealRing ℕ := inferInstance
