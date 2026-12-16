import Mathlib

-- @@SemidirectProduct|tc-group-to-monoid
example : (N : Type*) → (G : Type*) → [inst : Monoid N] → [inst_1 : Group G] → (G →* MulAut N) → Type (max u_1 u_2) := by exact?
