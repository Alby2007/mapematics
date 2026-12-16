import Mathlib

-- @@ConjAct.card|tc-fintype-drop
example : ∀ {G : Type*}, Fintype.card (ConjAct G) = Fintype.card G := by sorry

-- @@ConjAct.instFintype._aux_1|tc-fintype-drop
example : {G : Type*} → → Fintype (ConjAct G) := by sorry

-- @@ConjClasses.card_carrier|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] [inst_1 : Fintype G] (g : G) [inst_2 : Fintype ↑(ConjClasses.mk g).carrier]
    [inst_3 : Fintype ↥(MulAction.stabilizer (ConjAct G) g)],
    Fintype.card ↑(ConjClasses.mk g).carrier = Fintype.card G / Fintype.card ↥(MulAction.stabilizer (ConjAct G) g) := by sorry

-- @@MulAction.Quotient.coe_smul_out|tc-group-to-divisionmonoid
example : ∀ {G : Type*} {X : Type v} [inst : DivisionMonoid G] [inst_1 : Monoid X] [inst_2 : MulAction X G] (H : Subgroup G)
    [inst_3 : MulAction.QuotientAction X H] (b : X) (q : G ⧸ H), ↑(b • Quotient.out q) = b • q := by sorry

-- @@ConjClasses.card_carrier|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] [inst_1 : Fintype G] (g : G) [inst_2 : Fintype ↑(ConjClasses.mk g).carrier]
    [inst_3 : Fintype ↥(MulAction.stabilizer (ConjAct G) g)],
    Fintype.card ↑(ConjClasses.mk g).carrier = Fintype.card G / Fintype.card ↥(MulAction.stabilizer (ConjAct G) g) := by sorry

-- @@MulAction.Quotient.coe_smul_out|tc-group-to-monoid
example : ∀ {G : Type*} {X : Type v} [inst : Monoid G] [inst_1 : Monoid X] [inst_2 : MulAction X G] (H : Subgroup G)
    [inst_3 : MulAction.QuotientAction X H] (b : X) (q : G ⧸ H), ↑(b • Quotient.out q) = b • q := by sorry

-- @@ConjClasses.mk_bijOn|tc-group-to-divisionmonoid
example : ∀ (G : Type*) [inst : DivisionMonoid G], Set.BijOn ConjClasses.mk (↑(Subgroup.center G)) (ConjClasses.noncenter G)ᶜ := by sorry

-- @@Group.commGroupOfCenterEqTop._proof_1|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G], Subgroup.center G = ⊤ → ∀ (a b : G), a * b = b * a := by sorry

-- @@ConjClasses.mk_bijOn|tc-group-to-monoid
example : ∀ (G : Type*) [inst : Monoid G], Set.BijOn ConjClasses.mk (↑(Subgroup.center G)) (ConjClasses.noncenter G)ᶜ := by sorry

-- @@Group.commGroupOfCenterEqTop._proof_1|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G], Subgroup.center G = ⊤ → ∀ (a b : G), a * b = b * a := by sorry

-- @@DoubleCoset.bot_rel_eq_leftRel|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] (H : Subgroup G), ⇑(DoubleCoset.setoid ↑⊥ ↑H) = ⇑(QuotientGroup.leftRel H) := by sorry

-- @@DoubleCoset.disjoint_out|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] {H K : Subgroup G} {a b : DoubleCoset.Quotient ↑H ↑K},
    a ≠ b → Disjoint (DoubleCoset.doubleCoset (Quotient.out a) ↑H ↑K) (DoubleCoset.doubleCoset (Quotient.out b) ↑H ↑K) := by sorry

-- @@DoubleCoset.bot_rel_eq_leftRel|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] (H : Subgroup G), ⇑(DoubleCoset.setoid ↑⊥ ↑H) = ⇑(QuotientGroup.leftRel H) := by sorry

-- @@DoubleCoset.disjoint_out|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] {H K : Subgroup G} {a b : DoubleCoset.Quotient ↑H ↑K},
    a ≠ b → Disjoint (DoubleCoset.doubleCoset (Quotient.out a) ↑H ↑K) (DoubleCoset.doubleCoset (Quotient.out b) ↑H ↑K) := by sorry

-- @@Equiv.Perm.VectorsProdEqOne.card|tc-group-to-divisionmonoid
example : ∀ (G : Type*) [inst : DivisionMonoid G] (n : ℕ) [inst_1 : Fintype G],
    Fintype.card ↑(Equiv.Perm.vectorsProdEqOne G n) = Fintype.card G ^ (n - 1) := by sorry
