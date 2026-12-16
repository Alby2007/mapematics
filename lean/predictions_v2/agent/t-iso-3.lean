import Mathlib

theorem ringiso_of_bijective {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hf : Function.Bijective f) :
    ∃ (e : R ≃+* S), ∀ x, e x = f x :=
  ⟨RingEquiv.ofBijective f hf, fun x => rfl⟩
