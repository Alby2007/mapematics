import Mathlib

-- @@FixedBy.intermediateField.congr_simp|tc-field-to-divisionring
example : ∀ {M : Type*} [inst : Monoid M] (K : Type*) (F : Type v) [inst_1 : DivisionRing F] [inst_2 : MulSemiringAction M F]
    (m m_1 : M),
    m = m_1 →
      ∀ [inst_3 : Field K] [inst_4 : Algebra K F] [inst_5 : SMulCommClass M K F],
        FixedBy.intermediateField K F m = FixedBy.intermediateField K F m_1 := by sorry

-- @@IntermediateField.AdjoinPair.algebraMap_gen₁|tc-field-to-divisionring
example : ∀ (K : Type*) {L : Type*} [inst : DivisionRing K] [inst_1 : Field L] [inst_2 : Algebra K L] (x y : L),
    (algebraMap (↥K⟮x, y⟯) L) (IntermediateField.AdjoinPair.gen₁ K x y) = x := by sorry

-- @@FixedPoints.finrank_eq_card|tc-group-to-divisionmonoid
example : ∀ (G : Type*) (F : Type*) [inst : DivisionMonoid G] [inst_1 : Field F] [inst_2 : MulSemiringAction G F]
    [inst_3 : Fintype G] [FaithfulSMul G F], Module.finrank (↥(FixedPoints.subfield G F)) F = Fintype.card G := by sorry

-- @@FixedPoints.instFiniteDimensionalSubtypeMemSubfieldSubfield|tc-group-to-divisionmonoid
example : ∀ (G : Type*) [inst : DivisionMonoid G] (F : Type v) [inst_1 : Field F] [inst_2 : MulSemiringAction G F] [Finite G],
    FiniteDimensional (↥(FixedPoints.subfield G F)) F := by sorry

-- @@FixedPoints.finrank_eq_card|tc-group-to-monoid
example : ∀ (G : Type*) (F : Type*) [inst : Monoid G] [inst_1 : Field F] [inst_2 : MulSemiringAction G F]
    [inst_3 : Fintype G] [FaithfulSMul G F], Module.finrank (↥(FixedPoints.subfield G F)) F = Fintype.card G := by sorry

-- @@FixedPoints.instFiniteDimensionalSubtypeMemSubfieldSubfield|tc-group-to-monoid
example : ∀ (G : Type*) [inst : Monoid G] (F : Type v) [inst_1 : Field F] [inst_2 : MulSemiringAction G F] [Finite G],
    FiniteDimensional (↥(FixedPoints.subfield G F)) F := by sorry

-- @@FixedPoints.finrank_eq_card|tc-fintype-drop
example : ∀ (G : Type*) (F : Type*) [inst : Group G] [inst_1 : Field F] [inst_2 : MulSemiringAction G F] [FaithfulSMul G F], Module.finrank (↥(FixedPoints.subfield G F)) F = Fintype.card G := by sorry

-- @@FixedPoints.minpoly._proof_1|tc-fintype-drop
example : ∀ (G : Type*) [inst : Group G] (F : Type*) [inst_1 : Field F] [inst_2 : MulSemiringAction G F] (x x_1 : F), x_1 ∈ ↑(prodXSubSMul G F x).coeffs → ∀ (g : G), g • x_1 = x_1 := by sorry

-- @@FixedPoints.instFiniteDimensionalSubtypeMemSubfieldSubfield|tc-finite-drop
example : ∀ (G : Type*) [inst : Group G] (F : Type v) [inst_1 : Field F] [inst_2 : MulSemiringAction G F],
    FiniteDimensional (↥(FixedPoints.subfield G F)) F := by sorry

-- @@FixedPoints.isIntegral|tc-finite-drop
example : ∀ (G : Type*) [inst : Group G] (F : Type v) [inst_1 : Field F] [inst_2 : MulSemiringAction G F] (x : F),
    IsIntegral (↥(FixedPoints.subfield G F)) x := by sorry

-- @@Ideal.rank_eq|tc-commring-to-ring
example : ∀ {R : Type*} {S : Type*} [inst : Ring R] [StrongRankCondition R] [inst_2 : Ring S] [IsDomain S]
    [inst_4 : Algebra R S] {n : Type*} {m : Type*} [inst_5 : Fintype n] [inst_6 : Fintype m]
    (b : Module.Basis n R S) {I : Ideal S}, I ≠ ⊥ → ∀ (c : Module.Basis m R ↥I), Fintype.card m = Fintype.card n := by sorry

-- @@Ideal.rank_eq|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type*} {S : Type*} [inst : CommRing R] [StrongRankCondition R] [inst_2 : Ring S] [NoZeroDivisors S]
    [inst_4 : Algebra R S] {n : Type*} {m : Type*} [inst_5 : Fintype n] [inst_6 : Fintype m]
    (b : Module.Basis n R S) {I : Ideal S}, I ≠ ⊥ → ∀ (c : Module.Basis m R ↥I), Fintype.card m = Fintype.card n := by sorry

-- @@Submodule.inductionOnRank|tc-isdomain-to-nozerodivisors
example : {ι : Type w} →
    {R : Type*} →
      {M : Type*} →
        [inst : Ring R] →
          [StrongRankCondition R] →
            [inst_2 : AddCommGroup M] →
              [inst_3 : _root_.Module R M] →
                [NoZeroDivisors R] →
                  [Finite ι] →
                    Module.Basis ι R M →
                      (P : Submodule R M → Sort u_2) →
                        ((N : Submodule R M) →
                            ((N' : Submodule R M) →
                                N' ≤ N → (x : M) → x ∈ N → (∀ (c : R), ∀ y ∈ N', c • x + y = 0 → c = 0) → P N') →
                              P N) →
                          (N : Submodule R M) → P N := by sorry

-- @@Ideal.rank_eq|tc-fintype-drop
example : ∀ {R : Type*} {S : Type*} [inst : CommRing R] [StrongRankCondition R] [inst_2 : Ring S] [IsDomain S]
    [inst_4 : Algebra R S] {n : Type*} {m : Type*} [inst_6 : Fintype m]
    (b : Module.Basis n R S) {I : Ideal S}, I ≠ ⊥ → ∀ (c : Module.Basis m R ↥I), Fintype.card m = Fintype.card n := by sorry

-- @@InfiniteGalois.GaloisCoinsertionIntermediateFieldSubgroup._proof_1|tc-field-to-divisionring
example : ∀ {k : Type*} {K : Type*} [inst : DivisionRing k] [inst_1 : Field K] [inst_2 : Algebra k K] (E : IntermediateField k K)
    (H : (Subgroup Gal(K/k))ᵒᵈ), H ≤ E.fixingSubgroup ↔ E ≤ IntermediateField.fixedField H := by sorry
