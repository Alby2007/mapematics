import Mathlib

-- @@_private.Mathlib.FieldTheory.IntermediateField.Adjoin.Defs.0.IntermediateField.mem_adjoin_iff_div._simp_1_6|tc-commring-to-ring
example : ∀ {R : Type*R} {A : Type*A} [inst : Ring R] [inst_1 : Ring A] [inst_2 : Algebra R A] (s : Set A),
    Subring.closure (Set.range ⇑(algebraMap R A) ∪ s) = (Algebra.adjoin R s).toSubring := by sorry

-- @@_private.Mathlib.FieldTheory.IntermediateField.Adjoin.Defs.0.IntermediateField.mem_adjoin_iff_div._simp_1_7|tc-commring-to-ring
example : ∀ {R : Type*} {A : Type v} [inst : Ring R] [inst_1 : Ring A] [inst_2 : Algebra R A] {S : Subalgebra R A} {x : A},
    (x ∈ S.toSubring) = (x ∈ S) := by sorry

-- @@instFiniteAlgHomOfFinite|tc-modulefinite-drop
example : ∀ (R : Type*) [inst : CommSemiring R] (K : Type*) [inst_1 : Field K] [inst_2 : Algebra R K] (S : Type*)
    [inst_3 : Semiring S] [inst_4 : Algebra R S], Finite (S →ₐ[R] K) := by sorry

-- @@linearIndepOn_iff_notMem_span|tc-divisionring-to-ring
example : ∀ {ι : Type*'} {K : Type*} {V : Type*} [inst : Ring K] [inst_1 : AddCommGroup V]
    [inst_2 : _root_.Module K V] {v : ι → V} {s : Set ι},
    LinearIndepOn K v s ↔ ∀ i ∈ s, v i ∉ Submodule.span K (v '' (s \ {i})) := by sorry

-- @@linearIndependent_iff_notMem_span|tc-divisionring-to-ring
example : ∀ {ι : Type*'} {K : Type*} {V : Type*} [inst : Ring K] [inst_1 : AddCommGroup V]
    [inst_2 : _root_.Module K V] {v : ι → V},
    LinearIndependent K v ↔ ∀ (i : ι), v i ∉ Submodule.span K (v '' (Set.univ \ {i})) := by sorry

-- @@linearIndependent_toLinearMap|tc-commring-to-ring
example : ∀ (R : Type*) (A : Type v) (B : Type w) [inst : CommSemiring R] [inst_1 : Semiring A] [inst_2 : Algebra R A]
    [inst_3 : Ring B] [IsDomain B] [inst_5 : Algebra R B], LinearIndependent B AlgHom.toLinearMap := by sorry

-- @@prodXSubSMul.eq_1|tc-commring-to-ring
example : ∀ (G : Type*) [inst : Group G] [inst_1 : Fintype G] (R : Type*) [inst_2 : Ring R]
    [inst_3 : MulSemiringAction G R] (x : R),
    prodXSubSMul G R x = ∏ g, (Polynomial.X - Polynomial.C (MulAction.ofQuotientStabilizer G x g)) := by sorry

-- @@linearIndependent_toLinearMap|tc-isdomain-to-nozerodivisors
example : ∀ (R : Type*) (A : Type v) (B : Type w) [inst : CommSemiring R] [inst_1 : Semiring A] [inst_2 : Algebra R A]
    [inst_3 : CommRing B] [NoZeroDivisors B] [inst_5 : Algebra R B], LinearIndependent B AlgHom.toLinearMap := by sorry

-- @@minpoly.AlgHom.fintype|tc-commring-to-ring
example : (F : Type*) →
    (E : Type*) →
      (K : Type*) →
        [inst : Field F] →
          [inst_1 : Ring E] →
            [inst_2 : Ring K] →
              [IsDomain K] →
                [inst_4 : Algebra F E] → [inst_5 : Algebra F K] → [FiniteDimensional F E] → Fintype (E →ₐ[F] K) := by sorry

-- @@minpoly.add_algebraMap|tc-commring-to-ring
example : ∀ {A : Type*} [inst : Field A] {B : Type*} [inst_1 : Ring B] [inst_2 : Algebra A B] (x : B) (a : A),
    minpoly A (x + (algebraMap A B) a) = (minpoly A x).comp (Polynomial.X - Polynomial.C a) := by sorry

-- @@minpoly.AlgHom.fintype|tc-isdomain-to-nozerodivisors
example : (F : Type*) →
    (E : Type*) →
      (K : Type*) →
        [inst : Field F] →
          [inst_1 : Ring E] →
            [inst_2 : CommRing K] →
              [NoZeroDivisors K] →
                [inst_4 : Algebra F E] → [inst_5 : Algebra F K] → [FiniteDimensional F E] → Fintype (E →ₐ[F] K) := by sorry

-- @@minpoly.aux_inj_roots_of_min_poly|tc-isdomain-to-nozerodivisors
example : ∀ (F : Type*) (E : Type*) (K : Type*) [inst : Field F] [inst_1 : Ring E] [inst_2 : CommRing K]
    [inst_3 : NoZeroDivisors K] [inst_4 : Algebra F E] [inst_5 : Algebra F K] [inst_6 : FiniteDimensional F E],
    Function.Injective (minpoly.rootsOfMinPolyPiType F E K) := by sorry

-- @@minpoly._proof_1|tc-commring-to-ring
example : ∀ (A : Type*) [inst : Ring A], WellFounded fun p q => p.degree < q.degree := by sorry

-- @@minpoly.aeval_algHom|tc-commring-to-ring
example : ∀ (A : Type*) {B : Type*} {B' : Type*} [inst : Ring A] [inst_1 : Ring B] [inst_2 : Ring B']
    [inst_3 : Algebra A B] [inst_4 : Algebra A B'] (f : B →ₐ[A] B') (x : B), (Polynomial.aeval (f x)) (minpoly A x) = 0 := by sorry

-- @@minpoly.instAlgebraSubtypeMemSubringSubalgebraIntegralClosure._proof_1|tc-field-to-divisionring
example : ∀ {K : Type*} [inst : DivisionRing K], SubsemiringClass (Subring K) K := by sorry
