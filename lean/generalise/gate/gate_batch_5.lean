import Mathlib

-- @@Equiv.Perm.VectorsProdEqOne.equivVector|tc-group-to-divisionmonoid
example : (G : Type*) → [inst : DivisionMonoid G] → (n : ℕ) → ↑(Equiv.Perm.vectorsProdEqOne G n) ≃ List.Vector G (n - 1) := by sorry

-- @@Equiv.Perm.VectorsProdEqOne.card|tc-group-to-monoid
example : ∀ (G : Type*) [inst : Monoid G] (n : ℕ) [inst_1 : Fintype G],
    Fintype.card ↑(Equiv.Perm.vectorsProdEqOne G n) = Fintype.card G ^ (n - 1) := by sorry

-- @@Equiv.Perm.VectorsProdEqOne.equivVector|tc-group-to-monoid
example : (G : Type*) → [inst : Monoid G] → (n : ℕ) → ↑(Equiv.Perm.vectorsProdEqOne G n) ≃ List.Vector G (n - 1) := by sorry

-- @@Equiv.Perm.VectorsProdEqOne.card|tc-fintype-drop
example : ∀ (G : Type*) [inst : Group G] (n : ℕ),
    Fintype.card ↑(Equiv.Perm.vectorsProdEqOne G n) = Fintype.card G ^ (n - 1) := by sorry

-- @@Equiv.Perm.VectorsProdEqOne.instFintypeElemVectorVectorsProdEqOne|tc-fintype-drop
example : (G : Type*) → [inst : Group G] → (n : ℕ) → → Fintype ↑(Equiv.Perm.vectorsProdEqOne G n) := by sorry

-- @@Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl|tc-finite-drop
example : ∀ {m : Type*} {n : Type*} [Finite n] {σ : Equiv.Perm (m ⊕ n)},
    Set.MapsTo (⇑σ) (Set.range Sum.inl) (Set.range Sum.inl) → σ ∈ (Equiv.Perm.sumCongrHom m n).range := by sorry

-- @@Equiv.Perm.perm_mapsTo_inl_iff_mapsTo_inr|tc-finite-drop
example : ∀ {m : Type*} {n : Type*} [Finite n] (σ : Equiv.Perm (m ⊕ n)),
    Set.MapsTo (⇑σ) (Set.range Sum.inl) (Set.range Sum.inl) ↔ Set.MapsTo (⇑σ) (Set.range Sum.inr) (Set.range Sum.inr) := by sorry

-- @@Equiv.Perm.subgroupOfMulAction._proof_1|tc-group-to-divisionmonoid
example : ∀ (G : Type*) (H : Type*) [inst : DivisionMonoid G] [inst_1 : MulAction G H] [FaithfulSMul G H],
    Function.HasLeftInverse MulAction.toPerm := by sorry

-- @@Equiv.Perm.subgroupOfMulAction._proof_2|tc-group-to-divisionmonoid
example : ∀ (G : Type*) (H : Type*) [inst : DivisionMonoid G] [inst_1 : MulAction G H] [inst_2 : FaithfulSMul G H],
    Function.LeftInverse (Classical.choose ⋯) MulAction.toPerm := by sorry

-- @@Equiv.Perm.subgroupOfMulAction._proof_1|tc-group-to-monoid
example : ∀ (G : Type*) (H : Type*) [inst : Monoid G] [inst_1 : MulAction G H] [FaithfulSMul G H],
    Function.HasLeftInverse MulAction.toPerm := by sorry

-- @@Equiv.Perm.subgroupOfMulAction._proof_2|tc-group-to-monoid
example : ∀ (G : Type*) (H : Type*) [inst : Monoid G] [inst_1 : MulAction G H] [inst_2 : FaithfulSMul G H],
    Function.LeftInverse (Classical.choose ⋯) MulAction.toPerm := by sorry

-- @@ExponentExists.isMulTorsion|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G], Monoid.ExponentExists G → IsMulTorsion G := by sorry

-- @@IsMulTorsion.exponentExists|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G], IsMulTorsion G → (Set.range fun g => orderOf g).Finite → Monoid.ExponentExists G := by sorry

-- @@ExponentExists.isMulTorsion|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G], Monoid.ExponentExists G → IsMulTorsion G := by sorry

-- @@IsMulTorsion.exponentExists|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G], IsMulTorsion G → (Set.range fun g => orderOf g).Finite → Monoid.ExponentExists G := by sorry
