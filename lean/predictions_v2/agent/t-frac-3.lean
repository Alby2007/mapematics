import Mathlib

theorem localization_universal {R : Type*} [CommRing R] (M : Submonoid R)
    {T : Type*} [CommRing T] (f : R →+* T) (hf : ∀ m ∈ M, IsUnit (f m)) :
    ∃ (g : Localization M →+* T), ∀ x, g (algebraMap R (Localization M) x) = f x := by
  refine ⟨IsLocalization.lift (S := Localization M) (g := f) (fun y => hf y y.2), fun x => ?_⟩
  exact IsLocalization.lift_eq (hg := fun y => hf y y.2) x
