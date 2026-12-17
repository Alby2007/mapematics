import Mathlib

-- CANDIDATE v2-0180|Polynomial.Chebyshev.degree_U_natCast|tc-isdomain-to-nozerodivisors
example : ∀ (R : Type u_1) [inst : CommRing R] [NoZeroDivisors R] [NeZero 2] (n : ℕ), (Polynomial.Chebyshev.U R ↑n).degree = ↑n := by sorry

-- CANDIDATE v2-0181|Irreducible.isRoot_eq_bot_of_natDegree_ne_one|tc-commring-to-ring
example : ∀ {R : Type u} [inst : Ring R] {p : Polynomial R} [IsDomain R], Irreducible p → p.natDegree ≠ 1 → p.IsRoot = ⊥ := by sorry

-- CANDIDATE v2-0182|IsAlgClosed.splits|tc-field-to-commring-domain
example : ∀ {k : Type u} {inst : CommRing k} [self : IsAlgClosed k] (p : Polynomial k), p.Splits := by sorry

-- CANDIDATE v2-0183|IsAlgClosed.splits|tc-field-to-divisionring
example : ∀ {k : Type u} {inst : DivisionRing k} [self : IsAlgClosed k] (p : Polynomial k), p.Splits := by sorry

-- CANDIDATE v2-0184|Ideal.exists_forall_sub_mem_ideal|tc-finite-drop
example : ∀ {R : Type u_2} [inst : CommRing R] {ι : Type u_3} {I : ι → Ideal R}, Pairwise (Function.onFun IsCoprime I) → ∀ (x : ι → R), ∃ r, ∀ (i : ι), r - x i ∈ I i := by sorry

-- CANDIDATE v2-0185|card_alternatingGroup|tc-finite-drop-guarded
example : ∀ {α : Type u_1} [inst_1 : DecidableEq α] [Nontrivial α], Fintype.card ↥(alternatingGroup α) = (Fintype.card α).factorial / 2 := by sorry

-- CANDIDATE v2-0186|Subgroup.index_eq_card|tc-group-to-divisionmonoid
example : ∀ {G : Type u_1} [inst : DivisionMonoid G] (H : Subgroup G), H.index = Nat.card (G ⧸ H) := by sorry

-- CANDIDATE v2-0187|Subgroup.index_eq_card|tc-group-to-monoid
example : ∀ {G : Type u_1} [inst : Monoid G] (H : Subgroup G), H.index = Nat.card (G ⧸ H) := by sorry

-- CANDIDATE v2-0188|Polynomial.Chebyshev.degree_U_of_ne_neg_one|tc-isdomain-to-nozerodivisors
example : ∀ (R : Type u_1) [inst : CommRing R] [NoZeroDivisors R] [NeZero 2] (n : ℤ),
  n ≠ -1 → (Polynomial.Chebyshev.U R n).degree = ↑((n + 1).natAbs - 1) := by sorry

-- CANDIDATE v2-0189|Irreducible.not_isRoot_of_natDegree_ne_one|tc-commring-to-ring
example : ∀ {R : Type u} [inst : Ring R] {p : Polynomial R} [IsDomain R],
  Irreducible p → p.natDegree ≠ 1 → ∀ {x : R}, ¬p.IsRoot x := by sorry

-- CANDIDATE v2-0190|IsGalois.card_aut_eq_finrank|tc-field-to-commring-domain
example : ∀ (F : Type u_1) [inst : CommRing F] (E : Type u_2) [inst_1 : Field E] [inst_2 : Algebra F E] [FiniteDimensional F E]
  [IsGalois F E], Nat.card Gal(E/F) = Module.finrank F E := by sorry

-- CANDIDATE v2-0191|IsGalois.card_aut_eq_finrank|tc-field-to-divisionring
example : ∀ (F : Type u_1) [inst : DivisionRing F] (E : Type u_2) [inst_1 : Field E] [inst_2 : Algebra F E] [FiniteDimensional F E]
  [IsGalois F E], Nat.card Gal(E/F) = Module.finrank F E := by sorry

-- CANDIDATE v2-0192|Ideal.iInf_span_singleton|tc-finite-drop
example : ∀ {R : Type u} [inst : CommSemiring R] {ι : Type u_2} {I : ι → R}, (∀ (i j : ι), i ≠ j → IsCoprime (I i) (I j)) → ⨅ i, Ideal.span {I i} = Ideal.span {∏ i, I i} := by sorry

-- CANDIDATE v2-0193|orderOf_dvd_card|tc-finite-drop-guarded
example : ∀ {G : Type u_1} [inst : Group G] {x : G}, orderOf x ∣ Fintype.card G := by sorry

-- CANDIDATE v2-0194|Subgroup.index_mul_card|tc-group-to-divisionmonoid
example : ∀ {G : Type u_1} [inst : DivisionMonoid G] (H : Subgroup G), H.index * Nat.card ↥H = Nat.card G := by sorry
