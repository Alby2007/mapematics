import Mathlib

-- @@v2-0161|MulAction.toPerm_injective|tc-group-to-monoid
example : ∀ {α : Type u_5} {β : Type u_6} [inst : Monoid α] [inst_1 : MulAction α β] [FaithfulSMul α β],
  Function.Injective MulAction.toPerm := by sorry

-- @@v2-0162|Multiset.prod_X_sub_C_dvd_iff_le_roots|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u} [inst : CommRing R] [inst_1 : NoZeroDivisors R] {p : Polynomial R},
  p ≠ 0 → ∀ (s : Multiset R), (Multiset.map (fun a => Polynomial.X - Polynomial.C a) s).prod ∣ p ↔ s ≤ p.roots := by sorry

-- @@v2-0163|Submodule.index_smul_le|rw-ideal-twosided
example : ∀ {R : Type u_1} {M : Type u_2} [inst : Ring R] [inst_1 : AddCommGroup M] [inst_2 : _root_.Module R M] (I : Ideal R) [I.IsTwoSided]
  {N : Submodule R M} [Finite (R ⧸ I)] (s : Finset M),
  Submodule.span R ↑s = N →
    (I • N).toAddSubgroup.index ≤ (Submodule.toAddSubgroup I).index ^ s.card * N.toAddSubgroup.index := by sorry

-- @@v2-0164|_private.Mathlib.RingTheory.Polynomial.Resultant.Basic.0.Polynomial.resultant_eq_prod_eval._simp_1_1|rw-roots-to-evalset
example : ∀ {A : Type u_1} {B : Type u_2} [inst : Ring A] [inst_1 : CommRing B] [inst_3 : IsDomain B]
 {p : Polynomial A} {f : A →+* B},
 Function.Injective ⇑f → (Set.encard {x | Polynomial.eval x p = 0}) = p.natDegree → (Polynomial.map f p).roots = Multiset.map (⇑f) p.roots := by sorry

-- @@v2-0165|Ideal.eval₂_C_mk_eq_zero|tc-commring-to-ring
example : ∀ {R : Type u_1} [inst : Ring R] {I : Ideal R},
  ∀ f ∈ Ideal.map Polynomial.C I, (Polynomial.eval₂RingHom (Polynomial.C.comp (Ideal.Quotient.mk I)) Polynomial.X) f = 0 := by sorry

-- @@v2-0166|Irreducible.separable|tc-field-to-commring-domain
example : ∀ {F : Type u} [inst : CommRing F] [IsDomain F] [CharZero F] {f : Polynomial F}, Irreducible f → f.Separable := by sorry

-- @@v2-0168|isOfFinOrder_of_finite|tc-finite-drop
example : ∀ {G : Type u_1} [inst : LeftCancelMonoid G] (x : G), IsOfFinOrder x := by sorry

-- @@v2-0170|MulEquiv.isCyclic|tc-group-to-divisionmonoid
example : ∀ {G : Type u_2} {G' : Type u_3} [inst : DivisionMonoid G] [inst_1 : Group G'] (e : G ≃* G'), IsCyclic G ↔ IsCyclic G' := by sorry

-- @@v2-0172|Polynomial.Chebyshev.degree_T|tc-isdomain-to-nozerodivisors
example : ∀ (R : Type u_1) [inst : CommRing R] [NoZeroDivisors R] [NeZero 2] (n : ℤ), (Polynomial.Chebyshev.T R n).degree = ↑n.natAbs := by sorry

-- @@v2-0173|Ideal.is_fg_degreeLE|tc-commring-to-ring
example : ∀ {R : Type u} [inst : Ring R] [IsNoetherianRing R] (I : Ideal (Polynomial R)) (n : ℕ), (I.degreeLE ↑n).FG := by sorry

-- @@v2-0176|MvPolynomial.map_mvPolynomial_eq_eval₂|tc-finite-drop
example : ∀ {R : Type u} {σ : Type v} [inst : CommRing R] {S : Type u_2} [inst_1 : CommSemiring S] (ϕ : MvPolynomial σ R →+* S) (p : MvPolynomial σ R), ϕ p = MvPolynomial.eval₂ (ϕ.comp MvPolynomial.C) (fun s => ϕ (MvPolynomial.X s)) p := by sorry

-- @@v2-0180|Polynomial.Chebyshev.degree_U_natCast|tc-isdomain-to-nozerodivisors
example : ∀ (R : Type u_1) [inst : CommRing R] [NoZeroDivisors R] [NeZero 2] (n : ℕ), (Polynomial.Chebyshev.U R ↑n).degree = ↑n := by sorry

-- @@v2-0181|Irreducible.isRoot_eq_bot_of_natDegree_ne_one|tc-commring-to-ring
example : ∀ {R : Type u} [inst : Ring R] {p : Polynomial R} [IsDomain R], Irreducible p → p.natDegree ≠ 1 → p.IsRoot = ⊥ := by sorry

-- @@v2-0184|Ideal.exists_forall_sub_mem_ideal|tc-finite-drop
example : ∀ {R : Type u_2} [inst : CommRing R] {ι : Type u_3} {I : ι → Ideal R}, Pairwise (Function.onFun IsCoprime I) → ∀ (x : ι → R), ∃ r, ∀ (i : ι), r - x i ∈ I i := by sorry

-- @@v2-0188|Polynomial.Chebyshev.degree_U_of_ne_neg_one|tc-isdomain-to-nozerodivisors
example : ∀ (R : Type u_1) [inst : CommRing R] [NoZeroDivisors R] [NeZero 2] (n : ℤ),
  n ≠ -1 → (Polynomial.Chebyshev.U R n).degree = ↑((n + 1).natAbs - 1) := by sorry
