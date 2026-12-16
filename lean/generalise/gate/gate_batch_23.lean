import Mathlib

-- @@FiniteField.card_image_polynomial_eval|tc-commring-to-ring
example : ∀ {R : Type*} [inst : Ring R] [IsDomain R] [inst_2 : DecidableEq R] [inst_3 : Fintype R] {p : Polynomial R},
    0 < p.degree → Fintype.card R ≤ p.natDegree * (Finset.image (fun x => Polynomial.eval x p) Finset.univ).card := by sorry

-- @@Algebra.IsAlgebraic.algEquivEquivAlgHom.congr_simp|tc-isdomain-to-nozerodivisors
example : ∀ (K : Type*) (L : Type*) [inst : CommRing K] [inst_1 : NoZeroDivisors K] [inst_2 : Field L] [inst_3 : Algebra K L]
    [inst_4 : Module.IsTorsionFree K L] [inst_5 : Algebra.IsAlgebraic K L],
    Algebra.IsAlgebraic.algEquivEquivAlgHom K L = Algebra.IsAlgebraic.algEquivEquivAlgHom K L := by sorry

-- @@CharP.sq_add_sq|tc-isdomain-to-nozerodivisors
example : ∀ (R : Type*) [inst : Ring R] [NoZeroDivisors R] (p : ℕ) [NeZero p] [CharP R p] (x : ℤ), ∃ a b, ↑a ^ 2 + ↑b ^ 2 = ↑x := by sorry

-- @@Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits._proof_1|tc-field-to-divisionring
example : ∀ (A : Type*) [DivisionRing A], Nontrivial A := by sorry

-- @@Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits._proof_2|tc-field-to-divisionring
example : ∀ {F : Type*} {K : Type*} (A : Type*) [inst : DivisionRing F] [inst_1 : Field K] [inst_2 : Field A]
    [inst_3 : Algebra F K] [inst_4 : Algebra F A] (L : Type*) [inst_5 : Field L] [inst_6 : Algebra F L]
    [inst_7 : Algebra L A] [inst_8 : IsScalarTower F L A],
    (∀ (x : K), (Polynomial.map (algebraMap F L) (minpoly F x)).Splits) →
      ∀ (x : K), (Polynomial.map (algebraMap F ↥(IsScalarTower.toAlgHom F L A).fieldRange) (minpoly F x)).Splits := by sorry

-- @@Algebra.IsSeparable.of_integral|tc-isdomain-to-nozerodivisors
example : ∀ (F : Type*) [inst : Field F] (K : Type*) [inst_1 : Ring K] [inst_2 : Algebra F K] [NoZeroDivisors K]
    [Algebra.IsIntegral F K] [CharZero F], Algebra.IsSeparable F K := by sorry

-- @@IsSeparable.of_integral|tc-isdomain-to-nozerodivisors
example : ∀ (F : Type*) [inst : Field F] {K : Type*} [inst_1 : Ring K] [inst_2 : Algebra F K] [NoZeroDivisors K]
    [Algebra.IsIntegral F K] [CharZero F] (x : K), IsSeparable F x := by sorry

-- @@Algebra.adjoin.powerBasis'.congr_simp|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type*} {S : Type*} [inst : CommRing R] [inst_1 : CommRing S] [inst_2 : NoZeroDivisors R] [inst_3 : Algebra R S]
    [inst_4 : IsIntegrallyClosed R] [inst_5 : IsDomain S] [inst_6 : Module.IsTorsionFree R S] {x : S}
    (hx : IsIntegral R x), Algebra.adjoin.powerBasis' hx = Algebra.adjoin.powerBasis' hx := by sorry

-- @@Algebra.adjoin.powerBasis'.eq_1|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type*} {S : Type*} [inst : CommRing R] [inst_1 : CommRing S] [inst_2 : NoZeroDivisors R] [inst_3 : Algebra R S]
    [inst_4 : IsIntegrallyClosed R] [inst_5 : IsDomain S] [inst_6 : Module.IsTorsionFree R S] {x : S}
    (hx : IsIntegral R x), Algebra.adjoin.powerBasis' hx = (AdjoinRoot.powerBasis' ⋯).map (minpoly.equivAdjoin hx) := by sorry

-- @@AlgebraicClosure.Monics.map_eq_prod|tc-field-to-divisionring
example : ∀ (k : Type*) [inst : DivisionRing k] {f : AlgebraicClosure.Monics k},
    Polynomial.map (algebraMap k (AlgebraicClosure k)) ↑f =
      ∏ i,
        Polynomial.map (Ideal.Quotient.mk (AlgebraicClosure.maxIdeal k))
          (Polynomial.X - Polynomial.C (MvPolynomial.X ⟨f, i⟩)) := by sorry

-- @@AlgebraicClosure.Monics.splits_finsetProd|tc-field-to-divisionring
example : ∀ {k : Type*} [inst : DivisionRing k] {s : Finset (AlgebraicClosure.Monics k)} {f : AlgebraicClosure.Monics k},
    f ∈ s → (Polynomial.map (algebraMap k (∏ f ∈ s, ↑f).SplittingField) ↑f).Splits := by sorry

-- @@ClosedSubgroup.mk.congr_simp|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] [inst_1 : TopologicalSpace G] (toSubgroup toSubgroup_1 : Subgroup G)
    (e_toSubgroup : toSubgroup = toSubgroup_1) (isClosed' : IsClosed toSubgroup.carrier),
    { toSubgroup := toSubgroup, isClosed' := isClosed' } = { toSubgroup := toSubgroup_1, isClosed' := ⋯ } := by sorry

-- @@_private.Mathlib.FieldTheory.Galois.Infinite.0.InfiniteGalois.fixingSubgroup_fixedField._simp_1_3|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] (K : Subgroup G) (x : G), (x ∈ K.toSubmonoid) = (x ∈ K) := by sorry

-- @@ClosedSubgroup.mk.congr_simp|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] [inst_1 : TopologicalSpace G] (toSubgroup toSubgroup_1 : Subgroup G)
    (e_toSubgroup : toSubgroup = toSubgroup_1) (isClosed' : IsClosed toSubgroup.carrier),
    { toSubgroup := toSubgroup, isClosed' := isClosed' } = { toSubgroup := toSubgroup_1, isClosed' := ⋯ } := by sorry

-- @@_private.Mathlib.FieldTheory.Galois.Infinite.0.InfiniteGalois.fixingSubgroup_fixedField._simp_1_3|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] (K : Subgroup G) (x : G), (x ∈ K.toSubmonoid) = (x ∈ K) := by sorry
