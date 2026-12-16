import Mathlib

theorem ring_iso_of_ker_bot_surjective {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hk : RingHom.ker f = ⊥) (hs : Function.Surjective f) :
    ∃ (e : R ≃+* S), ∀ x, e x = f x := by
  have hinj : Function.Injective f := (RingHom.injective_iff_ker_eq_bot f).mpr hk
  exact ⟨RingEquiv.ofBijective f ⟨hinj, hs⟩, fun x => rfl⟩
