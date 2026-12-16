import Mathlib

theorem structural_quotient_additive {R : Type*} [Ring R] (I : Ideal R) [I.IsTwoSided] :
    ∃ (H : AddSubgroup R), ∀ x : R, x ∈ H ↔ x ∈ I := by exact?
