import Mathlib

theorem module_linear_independent_iff {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
    {ι : Type*} (v : ι → M) :
    LinearIndependent R v ↔ ∀ (s : Finset ι) (c : ι → R), (∑ i ∈ s, c i • v i) = 0 → ∀ i ∈ s, c i = 0 := by exact?
