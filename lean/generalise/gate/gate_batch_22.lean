import Mathlib

-- @@AlgEquiv.card_le|tc-field-to-divisionring
example : ∀ {F : Type*} {K : Type*} [inst : DivisionRing F] [inst_1 : Field K] [inst_2 : Algebra F K]
    [inst_3 : FiniteDimensional F K], Fintype.card Gal(K/F) ≤ Module.finrank F K := by sorry

-- @@AlgEquiv.fintype._proof_1|tc-field-to-divisionring
example : ∀ (V : Type*) [inst : DivisionRing V], IsDomain V := by sorry

-- @@AlgEquiv.fieldRange_eq_top|tc-field-to-divisionring
example : ∀ {F : Type*} [inst : DivisionRing F] {E : Type*} [inst_1 : Field E] [inst_2 : Algebra F E] {K : Type*}
    [inst_3 : Field K] [inst_4 : Algebra F K] (f : E ≃ₐ[F] K), (↑f).fieldRange = ⊤ := by sorry

-- @@AlgHom.fieldRange_eq_map|tc-field-to-divisionring
example : ∀ {F : Type*} [inst : DivisionRing F] {E : Type*} [inst_1 : Field E] [inst_2 : Algebra F E] {K : Type*}
    [inst_3 : Field K] [inst_4 : Algebra F K] (f : E →ₐ[F] K), f.fieldRange = IntermediateField.map f ⊤ := by sorry

-- @@AlgEquiv.ker_restrictNormalHom|tc-field-to-divisionring
example : ∀ {F : Type*} [inst : DivisionRing F] {K₁ : Type*} [inst_1 : Field K₁] [inst_2 : Algebra F K₁] (E : Type*)
    [inst_3 : Field E] [inst_4 : Algebra F E] [inst_5 : Algebra E K₁] [inst_6 : IsScalarTower F E K₁]
    [inst_7 : Normal F E], (AlgEquiv.restrictNormalHom E).ker = (IsScalarTower.toAlgHom F E K₁).fieldRange.fixingSubgroup := by sorry

-- @@AlgEquiv.restrictNormalHom.congr_simp|tc-field-to-divisionring
example : ∀ {F : Type*} [inst : DivisionRing F] {K₁ : Type*} [inst_1 : Field K₁] [inst_2 : Algebra F K₁] (E : Type*)
    [inst_3 : Field E] [inst_4 : Algebra F E] [inst_5 : Algebra E K₁] [inst_6 : IsScalarTower F E K₁]
    [inst_7 : Normal F E], AlgEquiv.restrictNormalHom E = AlgEquiv.restrictNormalHom E := by sorry

-- @@AlgEquiv.restrictNormal.congr_simp|tc-field-to-divisionring
example : ∀ {F : Type*} [inst : DivisionRing F] {K₁ : Type*} {K₂ : Type*} [inst_1 : Field K₁] [inst_2 : Field K₂]
    [inst_3 : Algebra F K₁] [inst_4 : Algebra F K₂] (χ χ_1 : K₁ ≃ₐ[F] K₂),
    χ = χ_1 →
      ∀ (E : Type*) [inst_5 : Field E] [inst_6 : Algebra F E] [inst_7 : Algebra E K₁] [inst_8 : Algebra E K₂]
        [inst_9 : IsScalarTower F E K₁] [inst_10 : IsScalarTower F E K₂] [inst_11 : Normal F E],
        χ.restrictNormal E = χ_1.restrictNormal E := by sorry

-- @@AlgEquiv.restrictNormalHom.eq_1|tc-field-to-divisionring
example : ∀ {F : Type*} [inst : DivisionRing F] {K₁ : Type*} [inst_1 : Field K₁] [inst_2 : Algebra F K₁] (E : Type*)
    [inst_3 : Field E] [inst_4 : Algebra F E] [inst_5 : Algebra E K₁] [inst_6 : IsScalarTower F E K₁]
    [inst_7 : Normal F E], AlgEquiv.restrictNormalHom E = MonoidHom.mk' (fun χ => χ.restrictNormal E) ⋯ := by sorry

-- @@AlgHom.card_of_splits|tc-field-to-divisionring
example : ∀ (F : Type*) (E : Type*) [inst : DivisionRing F] [inst_1 : Field E] [inst_2 : Algebra F E]
    [inst_3 : FiniteDimensional F E] [Algebra.IsSeparable F E] (L : Type*) [inst_5 : Field L] [inst_6 : Algebra F L],
    (∀ (x : E), (Polynomial.map (algebraMap F L) (minpoly F x)).Splits) → Fintype.card (E →ₐ[F] L) = Module.finrank F E := by sorry

-- @@AlgHom.card|tc-field-to-divisionring
example : ∀ (F : Type*) (E : Type*) [inst : DivisionRing F] [inst_1 : Field E] [inst_2 : Algebra F E]
    [inst_3 : FiniteDimensional F E] [Algebra.IsSeparable F E] (K : Type*) [inst_5 : Field K] [IsAlgClosed K]
    [inst_7 : Algebra F K], Fintype.card (E →ₐ[F] K) = Module.finrank F E := by sorry

-- @@AlgHom.card_of_powerBasis|tc-field-to-divisionring
example : ∀ {S : Type*} [inst : CommRing S] {K : Type*} {L : Type*} [inst_1 : DivisionRing K] [inst_2 : Field L]
    [inst_3 : Algebra K S] [inst_4 : Algebra K L] (pb : PowerBasis K S),
    IsSeparable K pb.gen → (Polynomial.map (algebraMap K L) (minpoly K pb.gen)).Splits → Fintype.card (S →ₐ[K] L) = pb.dim := by sorry

-- @@AlgHom.natCard_of_powerBasis|tc-field-to-divisionring
example : ∀ {S : Type*} [inst : CommRing S] {K : Type*} {L : Type*} [inst_1 : DivisionRing K] [inst_2 : Field L]
    [inst_3 : Algebra K S] [inst_4 : Algebra K L] (pb : PowerBasis K S),
    IsSeparable K pb.gen → (Polynomial.map (algebraMap K L) (minpoly K pb.gen)).Splits → Nat.card (S →ₐ[K] L) = pb.dim := by sorry

-- @@Algebra.IsAlgebraic.algEquivEquivAlgHom.congr_simp|tc-field-to-divisionring
example : ∀ (K : Type*) (L : Type*) [inst : CommRing K] [inst_1 : IsDomain K] [inst_2 : DivisionRing L] [inst_3 : Algebra K L]
    [inst_4 : Module.IsTorsionFree K L] [inst_5 : Algebra.IsAlgebraic K L],
    Algebra.IsAlgebraic.algEquivEquivAlgHom K L = Algebra.IsAlgebraic.algEquivEquivAlgHom K L := by sorry

-- @@FiniteField.Polynomial.expand_card|tc-field-to-divisionring
example : ∀ {K : Type*} [inst : DivisionRing K] [inst_1 : Fintype K] (f : Polynomial K),
    (Polynomial.expand K (Fintype.card K)) f = f ^ Fintype.card K := by sorry

-- @@Algebra.IsAlgebraic.algEquivEquivAlgHom.congr_simp|tc-commring-to-ring
example : ∀ (K : Type*) (L : Type*) [inst : Ring K] [inst_1 : IsDomain K] [inst_2 : Field L] [inst_3 : Algebra K L]
    [inst_4 : Module.IsTorsionFree K L] [inst_5 : Algebra.IsAlgebraic K L],
    Algebra.IsAlgebraic.algEquivEquivAlgHom K L = Algebra.IsAlgebraic.algEquivEquivAlgHom K L := by sorry
