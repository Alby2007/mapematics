import Mathlib

-- @@LinearIndependent.of_subsingleton|tc-isdomain-to-nozerodivisors
example : ∀ {ι : Type*'} {R : Type*} {M : Type*} [inst : Ring R] [inst_1 : AddCommGroup M] [inst_2 : _root_.Module R M]
    {v : ι → M} [NoZeroDivisors R] [Module.IsTorsionFree R M] [Subsingleton ι] (i : ι), v i ≠ 0 → LinearIndependent R v := by sorry

-- @@LinearMap.finrank_le_finrank_of_surjective|tc-modulefinite-drop
example : ∀ {R : Type*} {M : Type v} [inst : Semiring R] [inst_1 : AddCommMonoid M] [inst_2 : _root_.Module R M]
    [StrongRankCondition R] {M' : Type*} [inst_4 : AddCommMonoid M'] [inst_5 : _root_.Module R M']
    {f : M →ₗ[R] M'}, Function.Surjective ⇑f → Module.finrank R M' ≤ Module.finrank R M := by sorry

-- @@LinearMap.finrank_range_le|tc-modulefinite-drop
example : ∀ {R : Type*} {M : Type v} [inst : Semiring R] [inst_1 : AddCommMonoid M] [inst_2 : _root_.Module R M]
    [StrongRankCondition R] {M' : Type*} [inst_4 : AddCommMonoid M'] [inst_5 : _root_.Module R M']
    (f : M →ₗ[R] M'), Module.finrank R ↥f.range ≤ Module.finrank R M := by sorry

-- @@LinearMap.finrank_range_add_finrank_ker|tc-modulefinite-drop
example : ∀ {K : Type*} {V : Type v} [inst : Ring K] [HasRankNullity.{v, u} K] [StrongRankCondition K] [inst_3 : AddCommGroup V]
    [inst_4 : _root_.Module K V] {V₂ : Type v'} [inst_5 : AddCommGroup V₂] [inst_6 : _root_.Module K V₂] (f : V →ₗ[K] V₂), Module.finrank K ↥f.range + Module.finrank K ↥f.ker = Module.finrank K V := by sorry

-- @@Submodule.eq_top_iff_finrank_eq|tc-modulefinite-drop
example : ∀ {K : Type*} {V : Type v} [inst : DivisionRing K] [inst_1 : AddCommGroup V] [inst_2 : _root_.Module K V] {W : Submodule K V}, W = ⊤ ↔ Module.finrank K ↥W = Module.finrank K V := by sorry

-- @@Module.fintypeOfFintype|tc-fintype-drop
example : {ι : Type*} →
    {R : Type*} →
      {M : Type*} →
        [inst : Semiring R] →
          [inst_1 : AddCommMonoid M] →
            [inst_2 : _root_.Module R M] → [Fintype ι] → Module.Basis ι R M → → Fintype M := by sorry

-- @@Module.instFintypeElemExtendOfFiniteSubtypeMemSubmoduleSpan._proof_1|tc-divisionring-to-ring
example : ∀ {R : Type*} {M : Type*} [inst : Ring R] [inst_1 : AddCommGroup M] [inst_2 : _root_.Module R M]
    {s t : Set M} [Module.Finite R ↥(Submodule.span R t)] (hs : LinearIndepOn R id s) (hst : s ⊆ t),
    Nonempty (Fintype ↑(hs.extend hst)) := by sorry

-- @@Module.instFintypeElemExtendOfFiniteSubtypeMemSubmoduleSpan|tc-divisionring-to-ring
example : {R : Type*} →
    {M : Type*} →
      [inst : Ring R] →
        [inst_1 : AddCommGroup M] →
          [inst_2 : _root_.Module R M] →
            {s t : Set M} →
              [Module.Finite R ↥(Submodule.span R t)] →
                (hs : LinearIndepOn R id s) → (hst : s ⊆ t) → Fintype ↑(hs.extend hst) := by sorry

-- @@Polynomial.Gal.card_of_separable|tc-field-to-divisionring
example : ∀ {F : Type*} [inst : DivisionRing F] {p : Polynomial F}, p.Separable → Nat.card p.Gal = Module.finrank F p.SplittingField := by sorry

-- @@Polynomial.Gal.ext_iff|tc-field-to-divisionring
example : ∀ {F : Type*} [inst : DivisionRing F] {p : Polynomial F} {σ τ : p.Gal}, σ = τ ↔ ∀ x ∈ p.rootSet p.SplittingField, σ x = τ x := by sorry

-- @@Polynomial.IsSplittingField.algEquiv._proof_1|tc-field-to-divisionring
example : ∀ {K : Type*} [inst : DivisionRing K] (f : Polynomial K), (Polynomial.map (algebraMap K f.SplittingField) f).Splits := by sorry

-- @@Polynomial.IsSplittingField.algEquiv._proof_2|tc-field-to-divisionring
example : ∀ {K : Type*} (L : Type*) [inst : DivisionRing K] [inst_1 : Field L] [inst_2 : Algebra K L] (f : Polynomial K)
    [h : Polynomial.IsSplittingField K L f], Function.Bijective ⇑(Polynomial.IsSplittingField.lift L f ⋯) := by sorry

-- @@Polynomial.IsSplittingField.instFiniteSplittingField|tc-finite-drop
example : ∀ {K : Type v} [inst : Field K] (f : Polynomial K), Finite f.SplittingField := by sorry

-- @@Polynomial.isCoprime_iff_aeval_ne_zero|tc-commring-to-ring
example : ∀ {K : Type v} [inst : Field K] (f g : Polynomial K),
    IsCoprime f g ↔
      ∀ {A : Type v} [inst_1 : Ring A] [IsDomain A] [inst_3 : Algebra K A] (a : A),
        (Polynomial.aeval a) f ≠ 0 ∨ (Polynomial.aeval a) g ≠ 0 := by sorry

-- @@_private.Mathlib.FieldTheory.SplittingField.Construction.0.Polynomial.isCoprime_iff_aeval_ne_zero._simp_1_1|tc-commring-to-ring
example : ∀ {R : Type*} [inst : Ring R] {f g : Polynomial R}, ((AdjoinRoot.mk f) g = 0) = (f ∣ g) := by sorry
