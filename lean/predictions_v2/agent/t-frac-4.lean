import Mathlib

theorem localization_is_fraction {R : Type*} [CommRing R] (M : Submonoid R)
    (z : Localization M) :
    ∃ (x : R) (m : M), z * algebraMap R (Localization M) m = algebraMap R (Localization M) x := by
  obtain ⟨⟨x, m⟩, hx⟩ := IsLocalization.surj M z
  exact ⟨x, m, hx⟩
