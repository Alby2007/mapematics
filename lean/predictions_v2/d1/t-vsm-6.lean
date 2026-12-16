import Mathlib

theorem span_independent_free {R : Type*} [Ring R] [IsDomain R] {M : Type*} [AddCommGroup M] [Module R M]
    {ι : Type*} (v : ι → M) (hv : LinearIndependent R v) :
    ∃ (_ : Module.Free R (Submodule.span R (Set.range v))), True := by exact?
