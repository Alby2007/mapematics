import Mathlib

-- @@AddSubgroup.inertia._proof_1|tc-group-to-divisionmonoid
example : ∀ {M : Type*} [inst : AddGroup M] (I : AddSubgroup M) (G : Type*) [inst_1 : DivisionMonoid G] [inst_2 : MulAction G M]
  {a b : G}, a ∈ {σ | ∀ (x : M), σ • x - x ∈ I} → b ∈ {σ | ∀ (x : M), σ • x - x ∈ I} → ∀ (x : M), (a * b) • x - x ∈ I := by exact?
