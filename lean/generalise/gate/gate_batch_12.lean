import Mathlib

-- @@Subgroup.center_eq_iInf|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] {s : Set G},
    Subgroup.closure s = ⊤ → Subgroup.center G = ⨅ g ∈ s, Subgroup.centralizer {g} := by sorry

-- @@Subgroup.center_eq_infi'|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] {s : Set G},
    Subgroup.closure s = ⊤ → Subgroup.center G = ⨅ g, Subgroup.centralizer {↑g} := by sorry

-- @@Subgroup.exists_mem_sup._simp_2|tc-commgroup-to-group
example : ∀ {C : Type*} [inst : Group C] {s t : Subgroup C} {P : C → Prop},
    (∃ x ∈ s ⊔ t, P x) = ∃ x₁ ∈ s, ∃ x₂ ∈ t, P (x₁ * x₂) := by sorry

-- @@Subgroup.exists_mem_sup|tc-commgroup-to-group
example : ∀ {C : Type*} [inst : Group C] {s t : Subgroup C} {P : C → Prop},
    (∃ x ∈ s ⊔ t, P x) ↔ ∃ x₁ ∈ s, ∃ x₂ ∈ t, P (x₁ * x₂) := by sorry

-- @@Subgroup.index_normalCore_dvd_factorial_index|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] (H : Subgroup G) [H.FiniteIndex], H.normalCore.index ∣ H.index.factorial := by sorry

-- @@Subgroup.index_normalCore_le_factorial_index|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] (H : Subgroup G), H.normalCore.index ≤ H.index.factorial := by sorry

-- @@Subgroup.index_normalCore_dvd_factorial_index|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] (H : Subgroup G) [H.FiniteIndex], H.normalCore.index ∣ H.index.factorial := by sorry

-- @@Subgroup.index_normalCore_le_factorial_index|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] (H : Subgroup G), H.normalCore.index ≤ H.index.factorial := by sorry

-- @@Submodule.fg_toAddSubgroup|tc-commring-to-ring
example : ∀ {R : Type*} {M : Type*} [inst : Ring R] [Module.Finite ℤ R] [inst_2 : AddCommGroup M]
    [inst_3 : _root_.Module R M] {A : Submodule R M}, A.FG → A.toAddSubgroup.FG := by sorry

-- @@Submodule.isFiniteRelIndex_of_map_linearMapMulLeft_le|tc-commring-to-ring
example : ∀ {R : Type*} {K : Type*} [inst : Ring R] [inst_1 : CommRing K] [inst_2 : Algebra R K] [Module.Finite ℤ R]
    {A B : Submodule R K} {n : ℕ},
    n ≠ 0 → A.FG → Submodule.map (LinearMap.mulLeft R ↑n) A ≤ B → B.toAddSubgroup.IsFiniteRelIndex A.toAddSubgroup := by sorry

-- @@Sylow.card_coprime_index|tc-finite-drop
example : ∀ {G : Type*} [inst : Group G] {p : ℕ} [hp : Fact (Nat.Prime p)] (P : Sylow p G),
    (Nat.card ↥↑P).Coprime (↑P).index := by sorry

-- @@Sylow.card_eq_multiplicity|tc-finite-drop
example : ∀ {G : Type*} [inst : Group G] {p : ℕ} [hp : Fact (Nat.Prime p)] (P : Sylow p G),
    Nat.card ↥↑P = p ^ (Nat.card G).factorization p := by sorry

-- @@_private.Mathlib.Algebra.Group.Action.Faithful.0.faithfulSMul_iff._simp_1_1|tc-group-to-divisionmonoid
example : ∀ {G : Type*} {α : Type*} [inst : DivisionMonoid G] [inst_1 : MulAction G α] {g : G} {a b : α}, (g⁻¹ • a = b) = (a = g • b) := by sorry

-- @@faithfulSMul_iff|tc-group-to-divisionmonoid
example : ∀ {G : Type*} {α : Type*} [inst : DivisionMonoid G] [inst_1 : MulAction G α],
    FaithfulSMul G α ↔ ∀ (g : G), (∀ (a : α), g • a = a) → g = 1 := by sorry

-- @@_private.Mathlib.Algebra.Group.Action.Faithful.0.faithfulSMul_iff._simp_1_1|tc-group-to-monoid
example : ∀ {G : Type*} {α : Type*} [inst : Monoid G] [inst_1 : MulAction G α] {g : G} {a b : α}, (g⁻¹ • a = b) = (a = g • b) := by sorry
