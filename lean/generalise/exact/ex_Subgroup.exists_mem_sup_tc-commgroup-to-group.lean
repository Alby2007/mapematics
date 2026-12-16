import Mathlib

-- @@Subgroup.exists_mem_sup|tc-commgroup-to-group
example : ∀ {C : Type*} [inst : Group C] {s t : Subgroup C} {P : C → Prop},
  (∃ x ∈ s ⊔ t, P x) ↔ ∃ x₁ ∈ s, ∃ x₂ ∈ t, P (x₁ * x₂) := by exact?
