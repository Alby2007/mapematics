import Mathlib

-- @@CommGroup.equiv_prod_multiplicative_zmod_of_finite|tc-commgroup-to-group
example : ∀ (G : Type*) [inst : Group G] [Finite G],
    ∃ ι x n, (∀ (i : ι), 1 < n i) ∧ Nonempty (G ≃* ((i : ι) → Multiplicative (ZMod (n i)))) := by sorry

-- @@CommGroup.finite_of_fg_isMulTorsion|tc-commgroup-to-group
example : ∀ (G : Type*) [inst : Group G] [Group.FG G], IsMulTorsion G → Finite G := by sorry

-- @@CommGroup.normalizer_eq_top|tc-commgroup-to-group
example : ∀ {G : Type*} [inst : Group G] (s : Set G), Subgroup.normalizer s = ⊤ := by sorry

-- @@Commute.commutatorElement_pow_left|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] {a b : G}, Commute a ⁅a, b⁆ → ∀ (n : ℕ), ⁅a, b⁆ ^ n = ⁅a ^ n, b⁆ := by sorry

-- @@Commute.commutatorElement_pow_right|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] {a b : G}, Commute b ⁅a, b⁆ → ∀ (n : ℕ), ⁅a, b⁆ ^ n = ⁅a, b ^ n⁆ := by sorry

-- @@Commute.commutatorElement_pow_left|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] {a b : G}, Commute a ⁅a, b⁆ → ∀ (n : ℕ), ⁅a, b⁆ ^ n = ⁅a ^ n, b⁆ := by sorry

-- @@Commute.commutatorElement_pow_right|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] {a b : G}, Commute b ⁅a, b⁆ → ∀ (n : ℕ), ⁅a, b⁆ ^ n = ⁅a, b ^ n⁆ := by sorry

-- @@Commute.smul_left_iff._simp_2|tc-group-to-divisionmonoid
example : ∀ {G : Type*} {H : Type*} [inst : DivisionMonoid G] {g : G} [inst_1 : Mul H] [inst_2 : MulAction G H] [SMulCommClass G H H]
    [IsScalarTower G H H] {a b : H}, Commute (g • a) b = Commute a b := by sorry

-- @@Commute.smul_left_iff|tc-group-to-divisionmonoid
example : ∀ {G : Type*} {H : Type*} [inst : DivisionMonoid G] {g : G} [inst_1 : Mul H] [inst_2 : MulAction G H] [SMulCommClass G H H]
    [IsScalarTower G H H] {a b : H}, Commute (g • a) b ↔ Commute a b := by sorry

-- @@Commute.smul_left_iff._simp_2|tc-group-to-monoid
example : ∀ {G : Type*} {H : Type*} [inst : Monoid G] {g : G} [inst_1 : Mul H] [inst_2 : MulAction G H] [SMulCommClass G H H]
    [IsScalarTower G H H] {a b : H}, Commute (g • a) b = Commute a b := by sorry

-- @@Commute.smul_left_iff|tc-group-to-monoid
example : ∀ {G : Type*} {H : Type*} [inst : Monoid G] {g : G} [inst_1 : Mul H] [inst_2 : MulAction G H] [SMulCommClass G H H]
    [IsScalarTower G H H] {a b : H}, Commute (g • a) b ↔ Commute a b := by sorry

-- @@ConjAct.Subgroup.conjAction._proof_1|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] {H : Subgroup G} [hH : H.Normal] (g : ConjAct G) (h : ↥H),
    ConjAct.ofConjAct g * ↑h * (ConjAct.ofConjAct g)⁻¹ ∈ H := by sorry

-- @@ConjAct.Subgroup.conjAction|tc-group-to-divisionmonoid
example : {G : Type*} → [inst : DivisionMonoid G] → {H : Subgroup G} → [hH : H.Normal] → SMul (ConjAct G) ↥H := by sorry

-- @@ConjAct.Subgroup.conjAction._proof_1|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] {H : Subgroup G} [hH : H.Normal] (g : ConjAct G) (h : ↥H),
    ConjAct.ofConjAct g * ↑h * (ConjAct.ofConjAct g)⁻¹ ∈ H := by sorry

-- @@ConjAct.Subgroup.conjAction|tc-group-to-monoid
example : {G : Type*} → [inst : Monoid G] → {H : Subgroup G} → [hH : H.Normal] → SMul (ConjAct G) ↥H := by sorry
