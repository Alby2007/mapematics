import Mathlib

-- @@Subring.center.coe_inv|tc-divisionring-to-ring
example : ∀ {K : Type*} [inst : Ring K] (a : ↥(Subring.center K)), ↑a⁻¹ = (↑a)⁻¹ := by sorry

-- @@Subring.center_eq_top|tc-commring-to-ring
example : ∀ (R : Type*) [inst : Ring R], Subring.center R = ⊤ := by sorry

-- @@Subring.multiset_prod_mem|tc-commring-to-ring
example : ∀ {R : Type*} [inst : Ring R] (s : Subring R) (m : Multiset R), (∀ a ∈ m, a ∈ s) → m.prod ∈ s := by sorry

-- @@UniqueFactorizationMonoid.instIsIntegrallyClosed|tc-commring-to-ring
example : ∀ {A : Type*} [inst : Ring A] [IsDomain A] [UniqueFactorizationMonoid A], IsIntegrallyClosed A := by sorry

-- @@UniqueFactorizationMonoid.integer_of_integral|tc-commring-to-ring
example : ∀ {A : Type*} {K : Type*} [inst : Ring A] [IsDomain A] [UniqueFactorizationMonoid A] [inst_3 : Field K]
    [inst_4 : Algebra A K] [IsFractionRing A K] {x : K}, IsIntegral A x → IsLocalization.IsInteger A x := by sorry

-- @@UniqueFactorizationMonoid.instIsIntegrallyClosed|tc-isdomain-to-nozerodivisors
example : ∀ {A : Type*} [inst : CommRing A] [NoZeroDivisors A] [UniqueFactorizationMonoid A], IsIntegrallyClosed A := by sorry

-- @@UniqueFactorizationMonoid.integer_of_integral|tc-isdomain-to-nozerodivisors
example : ∀ {A : Type*} {K : Type*} [inst : CommRing A] [NoZeroDivisors A] [UniqueFactorizationMonoid A] [inst_3 : Field K]
    [inst_4 : Algebra A K] [IsFractionRing A K] {x : K}, IsIntegral A x → IsLocalization.IsInteger A x := by sorry

-- @@UniqueFactorizationMonoid.integer_of_integral|tc-field-to-divisionring
example : ∀ {A : Type*} {K : Type*} [inst : CommRing A] [IsDomain A] [UniqueFactorizationMonoid A] [inst_3 : DivisionRing K]
    [inst_4 : Algebra A K] [IsFractionRing A K] {x : K}, IsIntegral A x → IsLocalization.IsInteger A x := by sorry

-- @@_private.Mathlib.RingTheory.Polynomial.RationalRoot.0.UniqueFactorizationMonoid.integer_of_integral.match_1_1|tc-field-to-divisionring
example : ∀ {A : Type*} {K : Type*} [inst : CommRing A] [inst_1 : DivisionRing K] [inst_2 : Algebra A K] {x : K}
    (motive : IsIntegral A x → Prop) (x_1 : IsIntegral A x),
    (∀ (w : Polynomial A) (hp : w.Monic) (hx : Polynomial.eval₂ (algebraMap A K) x w = 0), motive ⋯) → motive x_1 := by sorry

-- @@AdjoinRoot.Minpoly.toAdjoin.eq_1|tc-commring-to-ring
example : ∀ (R : Type*) {S : Type*} [inst : Ring R] [inst_1 : CommRing S] [inst_2 : Algebra R S] (x : S),
    AdjoinRoot.Minpoly.toAdjoin R x = AdjoinRoot.liftAlgHom (minpoly R x) (Algebra.ofId R ↥R[x]) ⟨x, ⋯⟩ ⋯ := by sorry

-- @@Algebra.adjoin.powerBasis'._proof_1|tc-commring-to-ring
example : ∀ {R : Type*} {S : Type*} [inst : Ring R] [inst_1 : CommRing S] [inst_2 : Algebra R S] {x : S},
    IsIntegral R x → (minpoly R x).Monic := by sorry

-- @@AlgEquiv.Algebra.isSeparable_iff|tc-commring-to-ring
example : ∀ {F : Type*} {K : Type*} [inst : Ring F] [inst_1 : Ring K] [inst_2 : Algebra F K] {E : Type*}
    [inst_3 : Ring E] [inst_4 : Algebra F E] (e : K ≃ₐ[F] E), Algebra.IsSeparable F K ↔ Algebra.IsSeparable F E := by sorry

-- @@AlgEquiv.Algebra.isSeparable|tc-commring-to-ring
example : ∀ {F : Type*} {K : Type*} [inst : Ring F] [inst_1 : Ring K] [inst_2 : Algebra F K] {E : Type*}
    [inst_3 : Ring E] [inst_4 : Algebra F E] (e : K ≃ₐ[F] E) [Algebra.IsSeparable F K], Algebra.IsSeparable F E := by sorry

-- @@AlgEquiv.algebraicClosure|tc-field-to-divisionring
example : {F : Type*} →
    {E : Type*} →
      [inst : DivisionRing F] →
        [inst_1 : Field E] →
          [inst_2 : Algebra F E] →
            {K : Type*} →
              [inst_3 : Field K] →
                [inst_4 : Algebra F K] → (E ≃ₐ[F] K) → ↥(algebraicClosure F E) ≃ₐ[F] ↥(algebraicClosure F K) := by sorry

-- @@IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic|tc-field-to-divisionring
example : ∀ (F : Type*) (E : Type*) [inst : DivisionRing F] [inst_1 : Field E] [inst_2 : Algebra F E] {S : Set E},
    Algebra.IsAlgebraic F ↥(IntermediateField.adjoin F S) ↔ ∀ x ∈ S, IsAlgebraic F x := by sorry
