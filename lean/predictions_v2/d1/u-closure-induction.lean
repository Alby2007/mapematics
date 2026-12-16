import Mathlib

theorem unification_closure_induction_two {M : Type*} [Monoid M] {s : Set M}
    {motive : M → M → Prop}
    (hmem : ∀ x ∈ s, ∀ y ∈ s, motive x y)
    (h1 : ∀ y, motive 1 y)
    (hmul : ∀ x y z, motive x z → motive y z → motive (x * y) z)
    (x y : M) (hx : x ∈ Submonoid.closure s) (hy : y ∈ Submonoid.closure s) :
    motive x y := by exact?
