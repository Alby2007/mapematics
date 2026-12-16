import Mathlib

theorem quotient_ker_embeds {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :
    ∃ (i : (R ⧸ RingHom.ker f) →+* S), Function.Injective i :=
  ⟨RingHom.kerLift f, RingHom.kerLift_injective f⟩
