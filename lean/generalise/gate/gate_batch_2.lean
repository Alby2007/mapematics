import Mathlib

-- @@AddSubgroup.coe_mem_inertia|tc-group-to-divisionmonoid
example : ∀ {M : Type*} [inst : AddGroup M] {I : AddSubgroup M} {G : Type*} [inst_1 : DivisionMonoid G] [inst_2 : MulAction G M]
    {H : Subgroup G} {σ : ↥H}, ↑σ ∈ I.inertia G ↔ σ ∈ I.inertia ↥H := by sorry

-- @@AddSubgroup.inertia._proof_1|tc-group-to-divisionmonoid
example : ∀ {M : Type*} [inst : AddGroup M] (I : AddSubgroup M) (G : Type*) [inst_1 : DivisionMonoid G] [inst_2 : MulAction G M]
    {a b : G}, a ∈ {σ | ∀ (x : M), σ • x - x ∈ I} → b ∈ {σ | ∀ (x : M), σ • x - x ∈ I} → ∀ (x : M), (a * b) • x - x ∈ I := by sorry

-- @@AddSubgroup.coe_mem_inertia|tc-group-to-monoid
example : ∀ {M : Type*} [inst : AddGroup M] {I : AddSubgroup M} {G : Type*} [inst_1 : Monoid G] [inst_2 : MulAction G M]
    {H : Subgroup G} {σ : ↥H}, ↑σ ∈ I.inertia G ↔ σ ∈ I.inertia ↥H := by sorry

-- @@AddSubgroup.inertia._proof_1|tc-group-to-monoid
example : ∀ {M : Type*} [inst : AddGroup M] (I : AddSubgroup M) (G : Type*) [inst_1 : Monoid G] [inst_2 : MulAction G M]
    {a b : G}, a ∈ {σ | ∀ (x : M), σ • x - x ∈ I} → b ∈ {σ | ∀ (x : M), σ • x - x ∈ I} → ∀ (x : M), (a * b) • x - x ∈ I := by sorry

-- @@AddSubgroup.index_smul|tc-group-to-divisionmonoid
example : ∀ {G : Type*} {A : Type*} [inst : DivisionMonoid G] [inst_1 : AddGroup A] [inst_2 : DistribMulAction G A] (a : G)
    (S : AddSubgroup A), (a • S).index = S.index := by sorry

-- @@AddSubgroup.relIndex_pointwise_smul|tc-group-to-divisionmonoid
example : ∀ {G : Type*} {H : Type*} [inst : DivisionMonoid H] (h : H) [inst_1 : AddGroup G] [inst_2 : DistribMulAction H G]
    (J K : AddSubgroup G), (h • J).relIndex (h • K) = J.relIndex K := by sorry

-- @@AddSubgroup.index_smul|tc-group-to-monoid
example : ∀ {G : Type*} {A : Type*} [inst : Monoid G] [inst_1 : AddGroup A] [inst_2 : DistribMulAction G A] (a : G)
    (S : AddSubgroup A), (a • S).index = S.index := by sorry

-- @@AddSubgroup.relIndex_pointwise_smul|tc-group-to-monoid
example : ∀ {G : Type*} {H : Type*} [inst : Monoid H] (h : H) [inst_1 : AddGroup G] [inst_2 : DistribMulAction H G]
    (J K : AddSubgroup G), (h • J).relIndex (h • K) = J.relIndex K := by sorry

-- @@AddSubgroup.mem_toSubgroup'._simp_1|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] (S : AddSubgroup (Additive G)) (g : G),
    (g ∈ AddSubgroup.toSubgroup' S) = (Additive.ofMul g ∈ S) := by sorry

-- @@AddSubgroup.mem_toSubgroup'|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] (S : AddSubgroup (Additive G)) (g : G),
    g ∈ AddSubgroup.toSubgroup' S ↔ Additive.ofMul g ∈ S := by sorry

-- @@AddSubgroup.mem_toSubgroup'._simp_1|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] (S : AddSubgroup (Additive G)) (g : G),
    (g ∈ AddSubgroup.toSubgroup' S) = (Additive.ofMul g ∈ S) := by sorry

-- @@AddSubgroup.mem_toSubgroup'|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] (S : AddSubgroup (Additive G)) (g : G),
    g ∈ AddSubgroup.toSubgroup' S ↔ Additive.ofMul g ∈ S := by sorry

-- @@CommGroup.center_eq_top|tc-commgroup-to-group
example : ∀ {G : Type*} [inst : Group G], Subgroup.center G = ⊤ := by sorry

-- @@CommGroup.comap_torsion_of_injective|tc-commgroup-to-group
example : ∀ {G : Type*} {H : Type*} [inst : Group G] [inst_1 : CommGroup H] {f : G →* H},
    Function.Injective ⇑f → Subgroup.comap f (CommGroup.torsion H) = CommGroup.torsion G := by sorry

-- @@CommGroup.freeRank._proof_1|tc-commgroup-to-group
example : ∀ (G : Type*) [inst : Group G], (CommGroup.torsion G).Normal := by sorry
