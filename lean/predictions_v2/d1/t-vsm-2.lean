import Mathlib

theorem submodule_smul_mem {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
    (N : Submodule R M) (x : M) (hx : x ∈ N) (r : R) :
    r • x ∈ N := by exact?
