import Mathlib

theorem structural_fraction_representation {R : Type*} [CommRing R] [IsDomain R]
    (x : FractionRing R) :
    ∃ (a : R) (b : R), b ≠ 0 ∧ x * algebraMap R (FractionRing R) b = algebraMap R (FractionRing R) a := by
  obtain ⟨⟨a, ⟨b, hb⟩⟩, hx⟩ := IsLocalization.surj (nonZeroDivisors R) x
  exact ⟨a, b, mem_nonZeroDivisors_iff_ne_zero.mp hb, hx⟩
