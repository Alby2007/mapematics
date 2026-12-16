import Mathlib

-- @@InfiniteGalois.GaloisCoinsertionIntermediateFieldSubgroup._proof_2|tc-field-to-divisionring
example : ∀ {k : Type*} {K : Type*} [inst : DivisionRing k] [inst_1 : Field K] [inst_2 : Algebra k K] [IsGalois k K]
    (K_1 : IntermediateField k K),
    ((fun H => IntermediateField.fixedField H) ∘ ⇑OrderDual.toDual)
        ((⇑OrderDual.toDual ∘ fun E => E.fixingSubgroup) K_1) ≤
      K_1 := by sorry

-- @@IntermediateField.adjoin_rootSet_isSplittingField|tc-field-to-divisionring
example : ∀ {K : Type v} {L : Type w} [inst : DivisionRing K] [inst_1 : Field L] [inst_2 : Algebra K L] {p : Polynomial K},
    (Polynomial.map (algebraMap K L) p).Splits →
      Polynomial.IsSplittingField K (↥(IntermediateField.adjoin K (p.rootSet L))) p := by sorry

-- @@IntermediateField.isSplittingField_iff|tc-field-to-divisionring
example : ∀ {K : Type v} {L : Type w} [inst : DivisionRing K] [inst_1 : Field L] [inst_2 : Algebra K L] {p : Polynomial K}
    {F : IntermediateField K L},
    Polynomial.IsSplittingField K (↥F) p ↔
      (Polynomial.map (algebraMap K ↥F) p).Splits ∧ F = IntermediateField.adjoin K (p.rootSet L) := by sorry

-- @@Irreducible.dvd_iff_aeval_eq_zero|tc-field-to-divisionring
example : ∀ {A : Type*} {B : Type*} [inst : DivisionRing A] [inst_1 : Ring B] [inst_2 : Algebra A B] [Nontrivial B]
    {p q : Polynomial A}, Irreducible p → ∀ {b : B}, (Polynomial.aeval b) p = 0 → ((Polynomial.aeval b) q = 0 ↔ p ∣ q) := by sorry

-- @@_private.Mathlib.FieldTheory.Minpoly.Field.0.minpoly.dvd_iff.match_1_1|tc-field-to-divisionring
example : ∀ {A : Type*} {B : Type*} [inst : DivisionRing A] [inst_1 : Ring B] [inst_2 : Algebra A B] {x : B} {p : Polynomial A}
    (motive : minpoly A x ∣ p → Prop) (x_1 : minpoly A x ∣ p),
    (∀ (q : Polynomial A) (hq : p = minpoly A x * q), motive ⋯) → motive x_1 := by sorry

-- @@IsAlgClosed.algebraMap_bijective_of_isIntegral|tc-isdomain-to-nozerodivisors
example : ∀ {k : Type*} {K : Type*} [inst : Field k] [inst_1 : Ring K] [NoZeroDivisors K] [hk : IsAlgClosed k]
    [inst_3 : Algebra k K] [Algebra.IsIntegral k K], Function.Bijective ⇑(algebraMap k K) := by sorry

-- @@IsAlgClosed.lift|tc-isdomain-to-nozerodivisors
example : {M : Type w} →
    [inst : Field M] →
      [IsAlgClosed M] →
        {R : Type*} →
          [inst_2 : CommRing R] →
            [NoZeroDivisors R] →
              {S : Type v} →
                [inst_4 : CommRing S] →
                  [IsDomain S] →
                    [inst_6 : Algebra R S] →
                      [inst_7 : Algebra R M] →
                        [Module.IsTorsionFree R S] → [Module.IsTorsionFree R M] → [Algebra.IsAlgebraic R S] → S →ₐ[R] M := by sorry

-- @@IsAlgClosed.card_aroots_eq_natDegree_of_isUnit_leadingCoeff|tc-commring-to-ring
example : ∀ {A : Type*} {B : Type*} [inst : Ring A] [inst_1 : Field B] [IsAlgClosed B] [inst_3 : Algebra A B]
    {p : Polynomial A}, IsUnit p.leadingCoeff → (p.aroots B).card = p.natDegree := by sorry

-- @@IsAlgClosed.card_aroots_eq_natDegree_of_leadingCoeff_ne_zero|tc-commring-to-ring
example : ∀ {A : Type*} {B : Type*} [inst : Ring A] [inst_1 : Field B] [IsAlgClosed B] [inst_3 : Algebra A B]
    {p : Polynomial A}, (algebraMap A B) p.leadingCoeff ≠ 0 → (p.aroots B).card = p.natDegree := by sorry

-- @@IsGalois.of_fixed_field|tc-group-to-divisionmonoid
example : ∀ (E : Type*) [inst : Field E] (G : Type*) [inst_1 : DivisionMonoid G] [Finite G] [inst_3 : MulSemiringAction G E],
    IsGalois (↥(FixedPoints.subfield G E)) E := by sorry

-- @@MulSemiringAction.toAlgAut.congr_simp|tc-group-to-divisionmonoid
example : ∀ (G : Type*) (R : Type*) (A : Type*) [inst : CommSemiring R] [inst_1 : Semiring A] [inst_2 : Algebra R A]
    [inst_3 : DivisionMonoid G] [inst_4 : MulSemiringAction G A] [inst_5 : SMulCommClass G R A],
    MulSemiringAction.toAlgAut G R A = MulSemiringAction.toAlgAut G R A := by sorry

-- @@IsGalois.of_fixed_field|tc-group-to-monoid
example : ∀ (E : Type*) [inst : Field E] (G : Type*) [inst_1 : Monoid G] [Finite G] [inst_3 : MulSemiringAction G E],
    IsGalois (↥(FixedPoints.subfield G E)) E := by sorry

-- @@MulSemiringAction.toAlgAut.congr_simp|tc-group-to-monoid
example : ∀ (G : Type*) (R : Type*) (A : Type*) [inst : CommSemiring R] [inst_1 : Semiring A] [inst_2 : Algebra R A]
    [inst_3 : Monoid G] [inst_4 : MulSemiringAction G A] [inst_5 : SMulCommClass G R A],
    MulSemiringAction.toAlgAut G R A = MulSemiringAction.toAlgAut G R A := by sorry

-- @@IsGalois.of_fixed_field|tc-finite-drop
example : ∀ (E : Type*) [inst : Field E] (G : Type*) [inst_1 : Group G] [inst_3 : MulSemiringAction G E],
    IsGalois (↥(FixedPoints.subfield G E)) E := by sorry

-- @@LinearIndepOn.singleton|tc-isdomain-to-nozerodivisors
example : ∀ {ι : Type*'} {R : Type*} {M : Type*} [inst : Ring R] [inst_1 : AddCommGroup M] [inst_2 : _root_.Module R M]
    {v : ι → M} {i : ι} [NoZeroDivisors R] [Module.IsTorsionFree R M], v i ≠ 0 → LinearIndepOn R v {i} := by sorry
