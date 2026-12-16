import Mathlib

-- @@Abelianization.coe_lift_symm|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] {A : Type v} [inst_1 : Group A] [inst_2 : IsMulCommutative A],
    ⇑Group.Abelianization.lift.symm = fun x => x.comp Group.Abelianization.of := by sorry

-- @@Abelianization.commutator_le_ker|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] {A : Type v} [inst_1 : Group A] [IsMulCommutative A] (f : G →* A), commutator G ≤ f.ker := by sorry

-- @@Abelianization.coe_lift_symm|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] {A : Type v} [inst_1 : Group A] [inst_2 : IsMulCommutative A],
    ⇑Group.Abelianization.lift.symm = fun x => x.comp Group.Abelianization.of := by sorry

-- @@Abelianization.commutator_le_ker|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] {A : Type v} [inst_1 : Group A] [IsMulCommutative A] (f : G →* A), commutator G ≤ f.ker := by sorry

-- @@Abelianization.equivOfComm_apply|tc-commgroup-to-group
example : ∀ {H : Type*} [inst : Group H] (a : H), Group.Abelianization.equivOfComm a = Group.Abelianization.of a := by sorry

-- @@Abelianization.equivOfComm_symm_apply|tc-commgroup-to-group
example : ∀ {H : Type*} [inst : Group H] (a : Group.Abelianization H),
    Group.Abelianization.equivOfComm.symm a = (Group.Abelianization.lift (MonoidHom.id H)) a := by sorry

-- @@AddAction.card_orbit_mul_card_stabilizer_eq_card_addGroup|tc-fintype-drop
example : ∀ (G : Type*) {X : Type v} [inst : AddGroup G] [inst_1 : AddAction G X] (b : X)
    [inst_3 : Fintype ↑(AddAction.orbit G b)] [inst_4 : Fintype ↥(AddAction.stabilizer G b)],
    Fintype.card ↑(AddAction.orbit G b) * Fintype.card ↥(AddAction.stabilizer G b) = Fintype.card G := by sorry

-- @@AddAction.sum_card_fixedBy_eq_card_orbits_mul_card_addGroup|tc-fintype-drop
example : ∀ (G : Type*) (X : Type v) [inst : AddGroup G] [inst_1 : AddAction G X]
    [inst_3 : (g : G) → Fintype ↑(AddAction.fixedBy X g)] [inst_4 : Fintype (Quotient (AddAction.orbitRel G X))],
    ∑ g, Fintype.card ↑(AddAction.fixedBy X g) = Fintype.card (Quotient (AddAction.orbitRel G X)) * Fintype.card G := by sorry

-- @@AddAutAdditive._proof_1|tc-group-to-divisionmonoid
example : ∀ (G : Type*) [inst : DivisionMonoid G] (x x_1 : AddAut (Additive G)),
    MulEquiv.toAdditive.symm.toFun (x + x_1) = MulEquiv.toAdditive.symm.toFun (x + x_1) := by sorry

-- @@AddAutAdditive_apply_apply|tc-group-to-divisionmonoid
example : ∀ (G : Type*) [inst : DivisionMonoid G] (a : Additive G ≃+ Additive G) (x : G),
    ((AddAutAdditive G) a) x = Additive.toMul (a (Additive.ofMul x)) := by sorry

-- @@AddAutAdditive._proof_1|tc-group-to-monoid
example : ∀ (G : Type*) [inst : Monoid G] (x x_1 : AddAut (Additive G)),
    MulEquiv.toAdditive.symm.toFun (x + x_1) = MulEquiv.toAdditive.symm.toFun (x + x_1) := by sorry

-- @@AddAutAdditive_apply_apply|tc-group-to-monoid
example : ∀ (G : Type*) [inst : Monoid G] (a : Additive G ≃+ Additive G) (x : G),
    ((AddAutAdditive G) a) x = Additive.toMul (a (Additive.ofMul x)) := by sorry

-- @@AddCommGroup.equiv_directSum_zmod_of_finite'|tc-finite-drop
example : ∀ (G : Type*) [inst : AddCommGroup G],
    ∃ ι x n, (∀ (i : ι), 1 < n i) ∧ Nonempty (G ≃+ DirectSum ι fun i => ZMod (n i)) := by sorry

-- @@CommGroup.equiv_prod_multiplicative_zmod_of_finite|tc-finite-drop
example : ∀ (G : Type*) [inst : CommGroup G],
    ∃ ι x n, (∀ (i : ι), 1 < n i) ∧ Nonempty (G ≃* ((i : ι) → Multiplicative (ZMod (n i)))) := by sorry

-- @@AddCommGroup.freeRank_eq_zero_of_finite|tc-finite-drop
example : ∀ {G : Type*} [inst : AddCommGroup G], AddCommGroup.freeRank G = 0 := by sorry
