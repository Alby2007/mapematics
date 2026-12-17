import Mathlib

-- CANDIDATE v2-0120|Associated.roots_eq|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u} [inst : CommRing R] [inst_1 : NoZeroDivisors R] {p q : Polynomial R}, Associated p q → p.roots = q.roots := by sorry

-- CANDIDATE v2-0121|Ideal.Quotient.maximal_of_isField|rw-ideal-twosided
example : ∀ {R : Type u_4} [inst : Ring R] (I : Ideal R) [I.IsTwoSided], IsField (R ⧸ I) → I.IsMaximal := by sorry

-- CANDIDATE v2-0122|Polynomial.coeff_eq_esymm_roots_of_card|rw-roots-to-evalset
example : ∀ {R : Type u_1} [inst : Ring R] {p : Polynomial R},
 (Set.ncard {x | Polynomial.eval x p = 0}) = p.natDegree →
 ∀ {k : ℕ}, k ≤ p.natDegree → p.coeff k = p.leadingCoeff * (-1) ^ (p.natDegree - k) * p.roots.esymm (p.natDegree - k) := by sorry

-- CANDIDATE v2-0123|Submodule.index_smul_le|tc-commgroup-to-group
example : ∀ {R : Type u_1} {M : Type u_2} [inst : CommRing R] [inst_1 : AddGroup M] [inst_2 : _root_.Module R M] (I : Ideal R)
  {N : Submodule R M} [Finite (R ⧸ I)] (s : Finset M),
  Submodule.span R ↑s = N →
    (I • N).toAddSubgroup.index ≤ (Submodule.toAddSubgroup I).index ^ s.card * N.toAddSubgroup.index := by sorry

-- CANDIDATE v2-0124|minpoly.irreducible|tc-commring-to-ring
example : ∀ {A : Type u_1} {B : Type u_2} [inst : Ring A] [inst_1 : Ring B] [inst_2 : Algebra A B] {x : B} [IsDomain A]
  [IsDomain B], IsIntegral A x → Irreducible (minpoly A x) := by sorry

-- CANDIDATE v2-0125|InfiniteGalois.normal_iff_isGalois|tc-field-to-commring-domain
example : ∀ {k : Type u_1} {K : Type u_2} [inst : CommRing k] [inst_1 : Field K] [inst_2 : Algebra k K] (L : IntermediateField k K)
  [IsGalois k K], L.fixingSubgroup.Normal ↔ IsGalois k ↥L := by sorry

-- CANDIDATE v2-0126|InfiniteGalois.normal_iff_isGalois|tc-field-to-divisionring
example : ∀ {k : Type u_1} {K : Type u_2} [inst : DivisionRing k] [inst_1 : Field K] [inst_2 : Algebra k K] (L : IntermediateField k K)
  [IsGalois k K], L.fixingSubgroup.Normal ↔ IsGalois k ↥L := by sorry

-- CANDIDATE v2-0127|Equiv.Perm.closure_isSwap|tc-finite-drop
example : ∀ {α : Type u} [inst : DecidableEq α] , Subgroup.closure {σ | σ.IsSwap} = ⊤ := by sorry

-- CANDIDATE v2-0128|two_mul_nat_card_alternatingGroup|tc-finite-drop-guarded
example : ∀ {α : Type u_1} [inst_1 : DecidableEq α] [Nontrivial α], 2 * Nat.card ↥(alternatingGroup α) = Nat.card (Equiv.Perm α) := by sorry

-- CANDIDATE v2-0129|MonoidHom.map_inv|tc-group-to-divisionmonoid
example : ∀ {α : Type u_2} {β : Type u_3} [inst : DivisionMonoid α] [inst_1 : DivisionMonoid β] (f : α →* β) (a : α), f a⁻¹ = (f a)⁻¹ := by sorry

-- CANDIDATE v2-0130|MonoidHom.map_inv|tc-group-to-monoid
example : ∀ {α : Type u_2} {β : Type u_3} [inst : Monoid α] [inst_1 : DivisionMonoid β] (f : α →* β) (a : α), f a⁻¹ = (f a)⁻¹ := by sorry

-- CANDIDATE v2-0131|Irreducible.isRoot_eq_bot_of_natDegree_ne_one|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u} [inst : CommRing R] {p : Polynomial R} [NoZeroDivisors R], Irreducible p → p.natDegree ≠ 1 → p.IsRoot = ⊥ := by sorry

-- CANDIDATE v2-0132|Ideal.Quotient.smul_top|rw-ideal-twosided
example : ∀ {R : Type u_5} [inst : Ring R] (a : R) (I : Ideal R) [I.IsTwoSided], a • ⊤ = R ∙ Submodule.Quotient.mk a := by sorry

-- CANDIDATE v2-0133|Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq|rw-roots-to-evalset
example : ∀ {R : Type u} [inst : Ring R] {p : Polynomial R},
 p.Monic → (Set.ncard {x | Polynomial.eval x p = 0}) = p.natDegree → (Multiset.map (fun a => Polynomial.X - Polynomial.C a) p.roots).prod = p := by sorry

-- CANDIDATE v2-0134|Submodule.pow_smul_top_le|tc-commgroup-to-group
example : ∀ {R : Type u_1} [inst : Ring R] (I : Ideal R) (M : Type u_2) [inst_1 : AddGroup M] [inst_2 : _root_.Module R M]
  {m n : ℕ}, m ≤ n → I ^ n • ⊤ ≤ I ^ m • ⊤ := by sorry
