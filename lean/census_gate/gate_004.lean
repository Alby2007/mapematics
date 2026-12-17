import Mathlib

-- @@v2-0122|Polynomial.coeff_eq_esymm_roots_of_card|rw-roots-to-evalset
example : ∀ {R : Type u_1} [inst : Ring R] {p : Polynomial R},
 (Set.encard {x | Polynomial.eval x p = 0}) = p.natDegree →
 ∀ {k : ℕ}, k ≤ p.natDegree → p.coeff k = p.leadingCoeff * (-1) ^ (p.natDegree - k) * p.roots.esymm (p.natDegree - k) := by sorry

-- @@v2-0129|MonoidHom.map_inv|tc-group-to-divisionmonoid
example : ∀ {α : Type u_2} {β : Type u_3} [inst : DivisionMonoid α] [inst_1 : DivisionMonoid β] (f : α →* β) (a : α), f a⁻¹ = (f a)⁻¹ := by sorry

-- @@v2-0131|Irreducible.isRoot_eq_bot_of_natDegree_ne_one|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u} [inst : CommRing R] {p : Polynomial R} [NoZeroDivisors R], Irreducible p → p.natDegree ≠ 1 → p.IsRoot = ⊥ := by sorry

-- @@v2-0133|Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq|rw-roots-to-evalset
example : ∀ {R : Type u} [inst : Ring R] {p : Polynomial R},
 p.Monic → (Set.encard {x | Polynomial.eval x p = 0}) = p.natDegree → (Multiset.map (fun a => Polynomial.X - Polynomial.C a) p.roots).prod = p := by sorry

-- @@v2-0136|IntermediateField.adjoin.finrank|tc-field-to-commring-domain
example : ∀ {K : Type u} [inst : CommRing K] [IsDomain K] {L : Type u_3} [inst_1 : Field L] [inst_2 : Algebra K L] {x : L},
  IsIntegral K x → Module.finrank K ↥K⟮x⟯ = (minpoly K x).natDegree := by sorry

-- @@v2-0140|MulAction.card_orbit_mul_card_stabilizer_eq_card_group|tc-group-to-divisionmonoid
example : ∀ (G : Type u) {X : Type v} [inst : DivisionMonoid G] [inst_1 : MulAction G X] (b : X) [inst_2 : Fintype G]
  [inst_3 : Fintype ↑(MulAction.orbit G b)] [inst_4 : Fintype ↥(MulAction.stabilizer G b)],
  Fintype.card ↑(MulAction.orbit G b) * Fintype.card ↥(MulAction.stabilizer G b) = Fintype.card G := by sorry

-- @@v2-0141|MulAction.card_orbit_mul_card_stabilizer_eq_card_group|tc-group-to-monoid
example : ∀ (G : Type u) {X : Type v} [inst : Monoid G] [inst_1 : MulAction G X] (b : X) [inst_2 : Fintype G]
  [inst_3 : Fintype ↑(MulAction.orbit G b)] [inst_4 : Fintype ↥(MulAction.stabilizer G b)],
  Fintype.card ↑(MulAction.orbit G b) * Fintype.card ↥(MulAction.stabilizer G b) = Fintype.card G := by sorry

-- @@v2-0142|Irreducible.not_isRoot_of_natDegree_ne_one|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u} [inst : CommRing R] {p : Polynomial R} [NoZeroDivisors R],
  Irreducible p → p.natDegree ≠ 1 → ∀ {x : R}, ¬p.IsRoot x := by sorry

-- @@v2-0144|Polynomial.roots_map_of_injective_of_card_eq_natDegree|rw-roots-to-evalset
example : ∀ {A : Type u_1} {B : Type u_2} [inst : Ring A] [inst_1 : CommRing B] [inst_3 : IsDomain B]
 {p : Polynomial A} {f : A →+* B},
 Function.Injective ⇑f → (Set.encard {x | Polynomial.eval x p = 0}) = p.natDegree → Multiset.map (⇑f) p.roots = (Polynomial.map f p).roots := by sorry

-- @@v2-0150|MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group|tc-group-to-divisionmonoid
example : ∀ (G : Type u) (X : Type v) [inst : DivisionMonoid G] [inst_1 : MulAction G X] [inst_2 : Fintype G]
  [inst_3 : (g : G) → Fintype ↑(MulAction.fixedBy X g)] [inst_4 : Fintype (Quotient (MulAction.orbitRel G X))],
  ∑ g, Fintype.card ↑(MulAction.fixedBy X g) = Fintype.card (Quotient (MulAction.orbitRel G X)) * Fintype.card G := by sorry

-- @@v2-0151|MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group|tc-group-to-monoid
example : ∀ (G : Type u) (X : Type v) [inst : Monoid G] [inst_1 : MulAction G X] [inst_2 : Fintype G]
  [inst_3 : (g : G) → Fintype ↑(MulAction.fixedBy X g)] [inst_4 : Fintype (Quotient (MulAction.orbitRel G X))],
  ∑ g, Fintype.card ↑(MulAction.fixedBy X g) = Fintype.card (Quotient (MulAction.orbitRel G X)) * Fintype.card G := by sorry

-- @@v2-0152|IsPrimitiveRoot.minpoly_eq_cyclotomic_of_irreducible|tc-isdomain-to-nozerodivisors
example : ∀ {K : Type u_2} [inst : Field K] {R : Type u_3} [inst_1 : CommRing R] [NoZeroDivisors R] {μ : R} {n : ℕ}
  [inst_3 : Algebra K R],
  IsPrimitiveRoot μ n → Irreducible (Polynomial.cyclotomic n K) → ∀ [NeZero ↑n], Polynomial.cyclotomic n K = minpoly K μ := by sorry

-- @@v2-0153|Submodule.finite_quotient_smul|rw-ideal-twosided
example : ∀ {R : Type u_1} {M : Type u_2} [inst : Ring R] [inst_1 : AddCommGroup M] [inst_2 : _root_.Module R M] (I : Ideal R) [I.IsTwoSided]
  {N : Submodule R M} [Finite (R ⧸ I)] [Finite (M ⧸ N)], N.FG → Finite (M ⧸ I • N) := by sorry

-- @@v2-0154|Polynomial.roots_map_of_map_ne_zero_of_card_eq_natDegree|rw-roots-to-evalset
example : ∀ {A : Type u_1} {B : Type u_2} [inst : Ring A] [inst_1 : CommRing B] [inst_3 : IsDomain B]
 {p : Polynomial A} (f : A →+* B),
 Polynomial.map f p ≠ 0 → (Set.encard {x | Polynomial.eval x p = 0}) = p.natDegree → Multiset.map (⇑f) p.roots = (Polynomial.map f p).roots := by sorry

-- @@v2-0160|MulAction.toPerm_injective|tc-group-to-divisionmonoid
example : ∀ {α : Type u_5} {β : Type u_6} [inst : DivisionMonoid α] [inst_1 : MulAction α β] [FaithfulSMul α β],
  Function.Injective MulAction.toPerm := by sorry
