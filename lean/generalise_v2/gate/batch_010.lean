import Mathlib

-- CANDIDATE v2-0150|MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group|tc-group-to-divisionmonoid
example : ∀ (G : Type u) (X : Type v) [inst : DivisionMonoid G] [inst_1 : MulAction G X] [inst_2 : Fintype G]
  [inst_3 : (g : G) → Fintype ↑(MulAction.fixedBy X g)] [inst_4 : Fintype (Quotient (MulAction.orbitRel G X))],
  ∑ g, Fintype.card ↑(MulAction.fixedBy X g) = Fintype.card (Quotient (MulAction.orbitRel G X)) * Fintype.card G := by sorry

-- CANDIDATE v2-0151|MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group|tc-group-to-monoid
example : ∀ (G : Type u) (X : Type v) [inst : Monoid G] [inst_1 : MulAction G X] [inst_2 : Fintype G]
  [inst_3 : (g : G) → Fintype ↑(MulAction.fixedBy X g)] [inst_4 : Fintype (Quotient (MulAction.orbitRel G X))],
  ∑ g, Fintype.card ↑(MulAction.fixedBy X g) = Fintype.card (Quotient (MulAction.orbitRel G X)) * Fintype.card G := by sorry

-- CANDIDATE v2-0152|IsPrimitiveRoot.minpoly_eq_cyclotomic_of_irreducible|tc-isdomain-to-nozerodivisors
example : ∀ {K : Type u_2} [inst : Field K] {R : Type u_3} [inst_1 : CommRing R] [NoZeroDivisors R] {μ : R} {n : ℕ}
  [inst_3 : Algebra K R],
  IsPrimitiveRoot μ n → Irreducible (Polynomial.cyclotomic n K) → ∀ [NeZero ↑n], Polynomial.cyclotomic n K = minpoly K μ := by sorry

-- CANDIDATE v2-0153|Submodule.finite_quotient_smul|rw-ideal-twosided
example : ∀ {R : Type u_1} {M : Type u_2} [inst : Ring R] [inst_1 : AddCommGroup M] [inst_2 : _root_.Module R M] (I : Ideal R) [I.IsTwoSided]
  {N : Submodule R M} [Finite (R ⧸ I)] [Finite (M ⧸ N)], N.FG → Finite (M ⧸ I • N) := by sorry

-- CANDIDATE v2-0154|Polynomial.roots_map_of_map_ne_zero_of_card_eq_natDegree|rw-roots-to-evalset
example : ∀ {A : Type u_1} {B : Type u_2} [inst : Ring A] [inst_1 : CommRing B] [inst_3 : IsDomain B]
 {p : Polynomial A} (f : A →+* B),
 Polynomial.map f p ≠ 0 → (Set.ncard {x | Polynomial.eval x p = 0}) = p.natDegree → Multiset.map (⇑f) p.roots = (Polynomial.map f p).roots := by sorry

-- CANDIDATE v2-0155|Associated.roots_eq|tc-commring-to-ring
example : ∀ {R : Type u} [inst : Ring R] [inst_1 : IsDomain R] {p q : Polynomial R}, Associated p q → p.roots = q.roots := by sorry

-- CANDIDATE v2-0156|IntermediateField.fixingSubgroup_fixedField|tc-field-to-commring-domain
example : ∀ {F : Type u_1} [inst : CommRing F] {E : Type u_2} [inst_1 : Field E] [inst_2 : Algebra F E] (H : Subgroup Gal(E/F))
  [FiniteDimensional F E], (IntermediateField.fixedField H).fixingSubgroup = H := by sorry

-- CANDIDATE v2-0157|IntermediateField.fixingSubgroup_fixedField|tc-field-to-divisionring
example : ∀ {F : Type u_1} [inst : DivisionRing F] {E : Type u_2} [inst_1 : Field E] [inst_2 : Algebra F E] (H : Subgroup Gal(E/F))
  [FiniteDimensional F E], (IntermediateField.fixedField H).fixingSubgroup = H := by sorry

-- CANDIDATE v2-0158|IsCyclic.unique_zpow_zmod|tc-finite-drop
example : ∀ {α : Type u_1} {a : α} [inst : Group α] , (∀ (x : α), x ∈ Subgroup.zpowers a) → ∀ (x : α), ∃! n, x = a ^ n.val := by sorry

-- CANDIDATE v2-0159|FiniteField.isSplittingField_of_card_eq|tc-finite-drop-guarded
example : ∀ (p : ℕ) [h_prime : Fact (Nat.Prime p)] (n : ℕ) {K : Type u_1} [inst : Field K] [inst_2 : Algebra (ZMod p) K], Fintype.card K = p ^ n → Polynomial.IsSplittingField (ZMod p) K (Polynomial.X ^ p ^ n - Polynomial.X) := by sorry

-- CANDIDATE v2-0160|MulAction.toPerm_injective|tc-group-to-divisionmonoid
example : ∀ {α : Type u_5} {β : Type u_6} [inst : DivisionMonoid α] [inst_1 : MulAction α β] [FaithfulSMul α β],
  Function.Injective MulAction.toPerm := by sorry

-- CANDIDATE v2-0161|MulAction.toPerm_injective|tc-group-to-monoid
example : ∀ {α : Type u_5} {β : Type u_6} [inst : Monoid α] [inst_1 : MulAction α β] [FaithfulSMul α β],
  Function.Injective MulAction.toPerm := by sorry

-- CANDIDATE v2-0162|Multiset.prod_X_sub_C_dvd_iff_le_roots|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u} [inst : CommRing R] [inst_1 : NoZeroDivisors R] {p : Polynomial R},
  p ≠ 0 → ∀ (s : Multiset R), (Multiset.map (fun a => Polynomial.X - Polynomial.C a) s).prod ∣ p ↔ s ≤ p.roots := by sorry

-- CANDIDATE v2-0163|Submodule.index_smul_le|rw-ideal-twosided
example : ∀ {R : Type u_1} {M : Type u_2} [inst : Ring R] [inst_1 : AddCommGroup M] [inst_2 : _root_.Module R M] (I : Ideal R) [I.IsTwoSided]
  {N : Submodule R M} [Finite (R ⧸ I)] (s : Finset M),
  Submodule.span R ↑s = N →
    (I • N).toAddSubgroup.index ≤ (Submodule.toAddSubgroup I).index ^ s.card * N.toAddSubgroup.index := by sorry

-- CANDIDATE v2-0164|_private.Mathlib.RingTheory.Polynomial.Resultant.Basic.0.Polynomial.resultant_eq_prod_eval._simp_1_1|rw-roots-to-evalset
example : ∀ {A : Type u_1} {B : Type u_2} [inst : Ring A] [inst_1 : CommRing B] [inst_3 : IsDomain B]
 {p : Polynomial A} {f : A →+* B},
 Function.Injective ⇑f → (Set.ncard {x | Polynomial.eval x p = 0}) = p.natDegree → (Polynomial.map f p).roots = Multiset.map (⇑f) p.roots := by sorry
