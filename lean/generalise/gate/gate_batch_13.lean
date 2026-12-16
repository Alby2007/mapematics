import Mathlib

-- @@faithfulSMul_iff|tc-group-to-monoid
example : ∀ {G : Type*} {α : Type*} [inst : Monoid G] [inst_1 : MulAction G α],
    FaithfulSMul G α ↔ ∀ (g : G), (∀ (a : α), g • a = a) → g = 1 := by sorry

-- @@_private.Mathlib.Algebra.Group.Basic.0.mul_zpow_mul._simp_1_3|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] {a b c : G}, (a⁻¹ * b = c) = (b = a * c) := by sorry

-- @@_private.Mathlib.Algebra.Group.Basic.0.mul_zpow_mul._simp_1_4|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] {a b c : G}, (a = b * c⁻¹) = (a * c = b) := by sorry

-- @@_private.Mathlib.Algebra.Group.Basic.0.mul_zpow_mul._simp_1_3|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] {a b c : G}, (a⁻¹ * b = c) = (b = a * c) := by sorry

-- @@_private.Mathlib.Algebra.Group.Basic.0.mul_zpow_mul._simp_1_4|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] {a b c : G}, (a = b * c⁻¹) = (a * c = b) := by sorry

-- @@_private.Mathlib.GroupTheory.Coset.Defs.0.QuotientGroup.leftRel_apply._simp_1_3|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] {S : Type*} {H : S} [inst_1 : SetLike S G] [SubgroupClass S G] {P : G → Prop},
    (∃ x ∈ H, P x⁻¹) = ∃ x ∈ H, P x := by sorry

-- @@_private.Mathlib.GroupTheory.Coset.Defs.0.QuotientGroup.rightRel_apply._simp_1_1|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] {a b c : G}, (a * b⁻¹ = c) = (a = c * b) := by sorry

-- @@_private.Mathlib.GroupTheory.Coset.Defs.0.QuotientGroup.leftRel_apply._simp_1_3|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] {S : Type*} {H : S} [inst_1 : SetLike S G] [SubgroupClass S G] {P : G → Prop},
    (∃ x ∈ H, P x⁻¹) = ∃ x ∈ H, P x := by sorry

-- @@_private.Mathlib.GroupTheory.Coset.Defs.0.QuotientGroup.rightRel_apply._simp_1_1|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] {a b c : G}, (a * b⁻¹ = c) = (a = c * b) := by sorry

-- @@_private.Mathlib.GroupTheory.FiniteAbelian.Basic.0.Subgroup.isFiniteRelIndex_map_powMonoidHom_of_fg._simp_1_1|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] {H K : Subgroup G} {h : ↥K}, (h ∈ H.subgroupOf K) = (↑h ∈ H) := by sorry

-- @@_private.Mathlib.GroupTheory.FiniteAbelian.Basic.0.Subgroup.isFiniteRelIndex_map_powMonoidHom_of_fg._simp_1_1|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] {H K : Subgroup G} {h : ↥K}, (h ∈ H.subgroupOf K) = (↑h ∈ H) := by sorry

-- @@_private.Mathlib.GroupTheory.Perm.ClosureSwap.0.closure_of_isSwap_of_isPretransitive._simp_1_1|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] (H : Subgroup G), (H = ⊤) = ∀ (x : G), x ∈ H := by sorry

-- @@_private.Mathlib.GroupTheory.Perm.ClosureSwap.0.exists_smul_notMem_of_subset_orbit_closure._simp_1_4|tc-group-to-divisionmonoid
example : ∀ {G : Type*} {α : Type*} [inst : DivisionMonoid G] [inst_1 : MulAction G α] {a : α} {g : G},
    (g ∈ MulAction.stabilizer G a) = (g • a = a) := by sorry

-- @@_private.Mathlib.GroupTheory.Perm.ClosureSwap.0.closure_of_isSwap_of_isPretransitive._simp_1_1|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] (H : Subgroup G), (H = ⊤) = ∀ (x : G), x ∈ H := by sorry

-- @@_private.Mathlib.GroupTheory.Perm.ClosureSwap.0.exists_smul_notMem_of_subset_orbit_closure._simp_1_4|tc-group-to-monoid
example : ∀ {G : Type*} {α : Type*} [inst : Monoid G] [inst_1 : MulAction G α] {a : α} {g : G},
    (g ∈ MulAction.stabilizer G a) = (g • a = a) := by sorry
