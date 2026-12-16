import Mathlib

theorem ring_kernel_is_ideal {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :
    ∃ (I : Ideal R), ∀ x, x ∈ I ↔ f x = 0 :=
  ⟨RingHom.ker f, fun x => RingHom.mem_ker⟩
