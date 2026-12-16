import Mathlib

theorem localization_injective_nonzerodivisors {R : Type*} [CommRing R]
    (M : Submonoid R) (h : ∀ m ∈ M, ∀ x : R, m * x = 0 → x = 0) :
    Function.Injective (algebraMap R (Localization M)) := by exact?
