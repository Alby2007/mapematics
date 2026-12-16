import Mathlib

theorem eigenvalue_exists_endomorph {F : Type*} [Field F] [IsAlgClosed F]
    {M : Type*} [AddCommGroup M] [Module F M] [Module.Finite F M] [Nontrivial M]
    (f : Module.End F M) :
    ∃ (c : F), ∃ (x : M), x ≠ 0 ∧ f x = c • x := by sorry
