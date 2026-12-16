import Mathlib

-- @@Fintype.card_zmultiples|tc-fintype-drop
example : ∀ {G : Type*} [inst : AddGroup G] {x : G},
    Fintype.card ↥(AddSubgroup.zmultiples x) = addOrderOf x := by sorry

-- @@Fintype.card_zpowers|tc-fintype-drop
example : ∀ {G : Type*} [inst : Group G] {x : G}, Fintype.card ↥(Subgroup.zpowers x) = orderOf x := by sorry

-- @@Fintype.card_zpowers|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] [inst_1 : Fintype G] {x : G}, Fintype.card ↥(Subgroup.zpowers x) = orderOf x := by sorry

-- @@IsMulTorsionFree.of_not_isOfFinOrder|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G], (∀ ⦃a : G⦄, a ≠ 1 → ¬IsOfFinOrder a) → IsMulTorsionFree G := by sorry

-- @@Fintype.card_zpowers|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] [inst_1 : Fintype G] {x : G}, Fintype.card ↥(Subgroup.zpowers x) = orderOf x := by sorry

-- @@IsMulTorsionFree.of_not_isOfFinOrder|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G], (∀ ⦃a : G⦄, a ≠ 1 → ¬IsOfFinOrder a) → IsMulTorsionFree G := by sorry

-- @@Group.FG.eq_1|tc-group-to-divisionmonoid
example : ∀ (G : Type*) [inst : DivisionMonoid G], Group.FG G = IsMulFG G := by sorry

-- @@Group.exists_finite_of_isMulFG|tc-group-to-divisionmonoid
example : ∀ (G : Type*) [inst : DivisionMonoid G] [IsMulFG G], ∃ S, S.Finite ∧ Subgroup.closure S = ⊤ := by sorry

-- @@Group.FG.eq_1|tc-group-to-monoid
example : ∀ (G : Type*) [inst : Monoid G], Group.FG G = IsMulFG G := by sorry

-- @@Group.exists_finite_of_isMulFG|tc-group-to-monoid
example : ∀ (G : Type*) [inst : Monoid G] [IsMulFG G], ∃ S, S.Finite ∧ Subgroup.closure S = ⊤ := by sorry

-- @@Group.IsSolvable.casesOn|tc-group-to-divisionmonoid
example : {G : Type*} →
    [inst : DivisionMonoid G] →
      {motive : Group.IsSolvable G → Sort u} →
        (t : Group.IsSolvable G) → ((solvable : ∃ n, Subgroup.derivedSeries G n = ⊥) → motive ⋯) → motive t := by sorry

-- @@Group.IsSolvable.commutator_lt_of_ne_bot|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] [Group.IsSolvable G] {H : Subgroup G}, H ≠ ⊥ → ⁅H, H⁆ < H := by sorry

-- @@Group.IsSolvable.casesOn|tc-group-to-monoid
example : {G : Type*} →
    [inst : Monoid G] →
      {motive : Group.IsSolvable G → Sort u} →
        (t : Group.IsSolvable G) → ((solvable : ∃ n, Subgroup.derivedSeries G n = ⊥) → motive ⋯) → motive t := by sorry

-- @@Group.IsSolvable.commutator_lt_of_ne_bot|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] [Group.IsSolvable G] {H : Subgroup G}, H ≠ ⊥ → ⁅H, H⁆ < H := by sorry

-- @@Group.card_dvd_prod_orderOf|tc-group-to-divisionmonoid
example : ∀ (G : Type*) [inst : DivisionMonoid G] [inst_1 : Fintype G], Nat.card G ∣ ∏ g, orderOf g := by sorry
