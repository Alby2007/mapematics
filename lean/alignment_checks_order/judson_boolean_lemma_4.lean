import Mathlib

-- Judson L4 (for finite Boolean algebras): x ≤ y iff every atom a ≤ x satisfies a ≤ y.
-- mathlib requires IsAtomic; finite Boolean algebras are atomic.
theorem check_atomsep {α : Type} [BooleanAlgebra α] [IsAtomic α] {x y : α} :
    x ≤ y ↔ ∀ a : α, IsAtom a → a ≤ x → a ≤ y := by exact?
