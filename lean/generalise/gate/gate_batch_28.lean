import Mathlib

-- @@Polynomial.isCoprime_iff_aeval_ne_zero|tc-isdomain-to-nozerodivisors
example : ∀ {K : Type v} [inst : Field K] (f g : Polynomial K),
    IsCoprime f g ↔
      ∀ {A : Type v} [inst_1 : CommRing A] [NoZeroDivisors A] [inst_3 : Algebra K A] (a : A),
        (Polynomial.aeval a) f ≠ 0 ∨ (Polynomial.aeval a) g ≠ 0 := by sorry

-- @@Subalgebra.isSimpleOrder_of_finrank|tc-field-to-divisionring
example : ∀ {F : Type*} {E : Type*} [inst : DivisionRing F] [inst_1 : Ring E] [inst_2 : Algebra F E],
    Module.finrank F E = 2 → IsSimpleOrder (Subalgebra F E) := by sorry

-- @@Submodule.span_singleton_group_smul_eq|tc-group-to-divisionmonoid
example : ∀ (R : Type*) {M : Type*} [inst : Semiring R] [inst_1 : AddCommMonoid M] [inst_2 : _root_.Module R M]
    {G : Type*} [inst_3 : DivisionMonoid G] [inst_4 : SMul G R] [inst_5 : MulAction G M] [IsScalarTower G R M] (g : G) (x : M),
    R ∙ g • x = R ∙ x := by sorry

-- @@Submodule.span_singleton_group_smul_eq|tc-group-to-monoid
example : ∀ (R : Type*) {M : Type*} [inst : Semiring R] [inst_1 : AddCommMonoid M] [inst_2 : _root_.Module R M]
    {G : Type*} [inst_3 : Monoid G] [inst_4 : SMul G R] [inst_5 : MulAction G M] [IsScalarTower G R M] (g : G) (x : M),
    R ∙ g • x = R ∙ x := by sorry

-- @@ZMod.fieldRange_castHom_eq_bot|tc-divisionring-to-ring
example : ∀ {K : Type*} (p : ℕ) [inst : Fact (Nat.Prime p)] [inst_1 : Ring K] [inst_2 : CharP K p],
    (ZMod.castHom ⋯ K).fieldRange = ⊥ := by sorry

-- @@_private.Mathlib.FieldTheory.Finite.Basic.0.FiniteField.orderOf_frobeniusAlgHom._simp_1_1|tc-divisionring-to-ring
example : ∀ {K : Type*} {V : Type v} [inst : Ring K] [inst_1 : AddCommGroup V] [inst_2 : _root_.Module K V]
    [inst_3 : Fintype K] [inst_4 : Fintype V], Fintype.card K ^ Module.finrank K V = Fintype.card V := by sorry

-- @@_private.Mathlib.FieldTheory.AbelRuffini.0.induction_rad|tc-field-to-divisionring
example : ∀ {F : Type*} {E : Type*} [inst : DivisionRing F] [inst_1 : Field E] [inst_2 : Algebra F E] {x : E},
    x ∈ solvableByRad F E →
      ∀ {n : ℕ}, n ≠ 0 → Group.IsSolvable (minpoly F (x ^ n)).Gal → Group.IsSolvable (minpoly F x).Gal := by sorry

-- @@_private.Mathlib.FieldTheory.AbelRuffini.0.induction_step|tc-field-to-divisionring
example : ∀ {F : Type*} {E : Type*} [inst : DivisionRing F] [inst_1 : Field E] [inst_2 : Algebra F E] {x y z : E},
    x ∈ solvableByRad F E →
      y ∈ solvableByRad F E →
        z ∈ solvableByRad F E →
          Group.IsSolvable (minpoly F x).Gal →
            Group.IsSolvable (minpoly F y).Gal → z ∈ F⟮x, y⟯ → Group.IsSolvable (minpoly F z).Gal := by sorry

-- @@_private.Mathlib.FieldTheory.AlgebraicClosure.0.map_mem_algebraicClosure_iff._simp_1_2|tc-commring-to-ring
example : ∀ {A : Type*} {B : Type*} [inst : Ring A] [inst_1 : Ring B] [inst_2 : Algebra A B] {x : B} [Nontrivial A],
    IsIntegral A x = (minpoly A x ≠ 0) := by sorry

-- @@_private.Mathlib.FieldTheory.Finite.Basic.0.FiniteField.forall_pow_eq_one_iff._simp_1_1|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] {x y : G} [Finite G], (y ∈ Subgroup.zpowers x) = (y ∈ Submonoid.powers x) := by sorry

-- @@_private.Mathlib.FieldTheory.Finite.Basic.0.FiniteField.forall_pow_eq_one_iff._simp_1_1|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] {x y : G} [Finite G], (y ∈ Subgroup.zpowers x) = (y ∈ Submonoid.powers x) := by sorry

-- @@_private.Mathlib.FieldTheory.Finite.GaloisField.0.GaloisField.finrank._simp_1_2|tc-commring-to-ring
example : ∀ {R : Type*R} {A : Type*A} [inst : Ring R] [inst_1 : Ring A] [inst_2 : Algebra R A] {s : Set A} {x : A},
    (x ∈ Algebra.adjoin R s) = (x ∈ Subring.closure (Set.range ⇑(algebraMap R A) ∪ s)) := by sorry

-- @@galois_poly_separable|tc-commring-to-ring
example : ∀ {K : Type*} [inst : Ring K] (p q : ℕ) [CharP K p], p ∣ q → (Polynomial.X ^ q - Polynomial.X).Separable := by sorry

-- @@_private.Mathlib.FieldTheory.IntermediateField.Adjoin.Defs.0.Field.fg_iff_fg_top_bot._simp_1_1|tc-divisionring-to-ring
example : ∀ (L : Type v) [inst : Ring L], Field.FG L = ∃ S, Subfield.closure ↑S = ⊤ := by sorry

-- @@_private.Mathlib.FieldTheory.IntermediateField.Adjoin.Defs.0.IntermediateField.mem_adjoin_iff_div._simp_1_4|tc-divisionring-to-ring
example : ∀ {K : Type*} [inst : Ring K] (s : Subfield K) (x : K), (x ∈ s.toSubring) = (x ∈ s) := by sorry
