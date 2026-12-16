import Mathlib

theorem structural_kernel_iso {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hs : Function.Surjective f) :
    (RingHom.ker f = ⊥) ↔ Nonempty (R ≃+* S) := by
  constructor
  · intro hk
    have hinj : Function.Injective f := by
      rw [← RingHom.injective_iff_ker_eq_bot]; exact hk
    exact ⟨RingEquiv.ofBijective f ⟨hinj, hs⟩⟩
  · intro ⟨e⟩
    -- if an iso exists, f need not be injective — this direction is FALSE in general
    sorry
