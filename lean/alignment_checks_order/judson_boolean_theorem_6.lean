import Mathlib

-- Judson T6 part: De Morgan — complement of join is meet of complements.
theorem check_demorgan {α : Type} [BooleanAlgebra α] (x y : α) :
    (x ⊔ y)ᶜ = xᶜ ⊓ yᶜ := by exact?
