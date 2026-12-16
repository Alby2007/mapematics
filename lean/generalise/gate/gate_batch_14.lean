import Mathlib

-- @@_private.Mathlib.GroupTheory.Perm.Cycle.Basic.0.Equiv.Perm.IsCycle.commute_iff'._simp_1_4|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] (a : G) (n : ℤ), a ^ n * a = a ^ (n + 1) := by sorry

-- @@_private.Mathlib.GroupTheory.Perm.Cycle.Basic.0.Equiv.Perm.IsCycle.commute_iff'._simp_1_5|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] (a : G) (n : ℤ), a * a ^ n = a ^ (1 + n) := by sorry

-- @@_private.Mathlib.GroupTheory.Perm.Cycle.Basic.0.Equiv.Perm.IsCycle.commute_iff'._simp_1_4|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] (a : G) (n : ℤ), a ^ n * a = a ^ (n + 1) := by sorry

-- @@_private.Mathlib.GroupTheory.Perm.Cycle.Basic.0.Equiv.Perm.IsCycle.commute_iff'._simp_1_5|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] (a : G) (n : ℤ), a * a ^ n = a ^ (1 + n) := by sorry

-- @@_private.Mathlib.GroupTheory.Perm.Cycle.Factors.0.Equiv.Perm.mem_cycleFactorsFinset_conj._simp_1_5|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] (a : G) (m n : ℤ), a ^ m * a ^ n = a ^ (m + n) := by sorry

-- @@_private.Mathlib.GroupTheory.Perm.Cycle.Factors.0.Equiv.Perm.mem_cycleFactorsFinset_conj._simp_1_5|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] (a : G) (m n : ℤ), a ^ m * a ^ n = a ^ (m + n) := by sorry

-- @@_private.Mathlib.GroupTheory.Perm.Finite.0.Equiv.Perm.apply_mem_fixedPoints_iff_mem_of_mem_centralizer._simp_1_1|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] {g k : G}, (k ∈ Subgroup.centralizer {g}) = Commute k g := by sorry

-- @@_private.Mathlib.GroupTheory.Perm.Finite.0.Equiv.Perm.apply_mem_fixedPoints_iff_mem_of_mem_centralizer._simp_1_1|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] {g k : G}, (k ∈ Subgroup.centralizer {g}) = Commute k g := by sorry

-- @@_private.Mathlib.GroupTheory.SpecificGroups.Alternating.0.Equiv.altCongrHom._simp_1|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] {H K : Subgroup G}, (H = K) = ∀ (x : G), x ∈ H ↔ x ∈ K := by sorry

-- @@_private.Mathlib.GroupTheory.SpecificGroups.Alternating.0.alternatingGroup.center_eq_bot._simp_1_1|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] {x : G}, (x ∈ ⊥) = (x = 1) := by sorry

-- @@_private.Mathlib.GroupTheory.SpecificGroups.Alternating.0.Equiv.altCongrHom._simp_1|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] {H K : Subgroup G}, (H = K) = ∀ (x : G), x ∈ H ↔ x ∈ K := by sorry

-- @@_private.Mathlib.GroupTheory.SpecificGroups.Alternating.0.alternatingGroup.center_eq_bot._simp_1_1|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] {x : G}, (x ∈ ⊥) = (x = 1) := by sorry

-- @@_private.Mathlib.GroupTheory.SpecificGroups.Alternating.Simple.0.alternatingGroup.mem_map_kleinFour_ofSubtype._simp_1_1|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] {N : Type*} [inst_1 : Group N] {f : G →* N} {K : Subgroup G} {y : N},
    (y ∈ Subgroup.map f K) = ∃ x ∈ K, f x = y := by sorry

-- @@_private.Mathlib.GroupTheory.SpecificGroups.Alternating.Simple.0.alternatingGroup.mem_map_kleinFour_ofSubtype._simp_1_1|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] {N : Type*} [inst_1 : Group N] {f : G →* N} {K : Subgroup G} {y : N},
    (y ∈ Subgroup.map f K) = ∃ x ∈ K, f x = y := by sorry

-- @@_private.Mathlib.GroupTheory.SpecificGroups.Dihedral.0.DihedralGroup.center_eq_bot_of_odd_ne_one._simp_1_1|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] (H : Subgroup G), (H = ⊥) = ∀ x ∈ H, x = 1 := by sorry
