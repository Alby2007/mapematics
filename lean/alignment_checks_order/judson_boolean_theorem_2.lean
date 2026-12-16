import Mathlib

-- Judson T2 part: lattice absorption law.
theorem check_absorb {α : Type} [Lattice α] (a b : α) :
    a ⊓ (a ⊔ b) = a := by exact?
