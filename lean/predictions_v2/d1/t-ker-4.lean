import Mathlib

theorem ring_ker_comp_of_injective {R S T : Type*} [Ring R] [Ring S] [Ring T]
    (f : R →+* S) (g : S →+* T) (hg : Function.Injective g) :
    RingHom.ker (g.comp f) = RingHom.ker f := by exact?
