import Mathlib

-- @@FiniteDimensional.LinearEquiv.quotEquivOfEquiv._proof_2|tc-divisionring-to-ring
example : ∀ {K : Type*} [inst : Ring K], RingHomInvPair (RingHom.id K) (RingHom.id K) := by exact?
