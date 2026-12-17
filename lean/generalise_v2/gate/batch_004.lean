import Mathlib

-- CANDIDATE v2-0060|Field.exists_primitive_element_of_finite_bot|tc-field-to-divisionring
example : ∀ (F : Type u_1) [inst : DivisionRing F] (E : Type u_2) [inst_1 : Field E] [inst_2 : Algebra F E] [Finite F]
  [FiniteDimensional F E], ∃ α, F⟮α⟯ = ⊤ := by sorry

-- CANDIDATE v2-0061|orderOf_pow|tc-finite-drop
example : ∀ {G : Type u_1} [inst : LeftCancelMonoid G] {n : ℕ} (x : G), orderOf (x ^ n) = orderOf x / (orderOf x).gcd n := by sorry

-- CANDIDATE v2-0062|Sylow.exists_subgroup_card_pow_prime|tc-finite-drop-guarded
example : ∀ {G : Type u} [inst : Group G] (p : ℕ) {n : ℕ} [Fact (Nat.Prime p)], p ^ n ∣ Nat.card G → ∃ K, Nat.card ↥K = p ^ n := by sorry

-- CANDIDATE v2-0063|Equiv.Perm.closure_three_cycles_eq_alternating|tc-group-to-divisionmonoid
example : ∀ {α : Type u_1} [inst : Fintype α] [inst_1 : DecidableEq α], Subgroup.closure {σ | σ.IsThreeCycle} = alternatingDivisionMonoid α := by sorry

-- CANDIDATE v2-0064|Equiv.Perm.closure_three_cycles_eq_alternating|tc-group-to-monoid
example : ∀ {α : Type u_1} [inst : Fintype α] [inst_1 : DecidableEq α], Subgroup.closure {σ | σ.IsThreeCycle} = alternatingMonoid α := by sorry

-- CANDIDATE v2-0065|Polynomial.card_roots|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u} [inst : CommRing R] [inst_1 : NoZeroDivisors R] {p : Polynomial R}, p ≠ 0 → ↑p.roots.card ≤ p.degree := by sorry

-- CANDIDATE v2-0066|Ideal.Quotient.algebraMap_eq|rw-ideal-twosided
example : ∀ {R : Type u_5} [inst : Ring R] (I : Ideal R) [I.IsTwoSided], algebraMap R (R ⧸ I) = Ideal.Quotient.mk I := by sorry

-- CANDIDATE v2-0067|Polynomial.card_roots_le_one_of_irreducible|rw-roots-to-evalset
example : ∀ {R : Type u} [inst : Ring R] {p : Polynomial R}, Irreducible p → (Set.ncard {x | Polynomial.eval x p = 0}) ≤ 1 := by sorry

-- CANDIDATE v2-0068|Polynomial.sup_aeval_range_eq_top_of_isCoprime|tc-commgroup-to-group
example : ∀ {R : Type u} {M : Type w} [inst : CommRing R] [inst_1 : AddGroup M] [inst_2 : _root_.Module R M] (f : M →ₗ[R] M)
  {p q : Polynomial R}, IsCoprime p q → ((Polynomial.aeval f) p).range ⊔ ((Polynomial.aeval f) q).range = ⊤ := by sorry

-- CANDIDATE v2-0069|Polynomial.content_mul|tc-commring-to-ring
example : ∀ {R : Type u_2} [inst : Ring R] [inst_1 : StrongNormalizedGCDMonoid R] {p q : Polynomial R},
  (p * q).content = p.content * q.content := by sorry

-- CANDIDATE v2-0070|FiniteField.card|tc-field-to-commring-domain
example : ∀ (K : Type u_1) [inst : CommRing K] [inst_1 : Fintype K] (p : ℕ) [CharP K p], ∃ n, Nat.Prime p ∧ Fintype.card K = p ^ ↑n := by sorry

-- CANDIDATE v2-0071|FiniteField.card|tc-field-to-divisionring
example : ∀ (K : Type u_1) [inst : DivisionRing K] [inst_1 : Fintype K] (p : ℕ) [CharP K p], ∃ n, Nat.Prime p ∧ Fintype.card K = p ^ ↑n := by sorry

-- CANDIDATE v2-0072|Field.exists_primitive_element_of_finite_bot|tc-finite-drop
example : ∀ (F : Type u_1) [inst : Field F] (E : Type u_2) [inst_1 : Field E] [inst_2 : Algebra F E] [FiniteDimensional F E], ∃ α, F⟮α⟯ = ⊤ := by sorry

-- CANDIDATE v2-0073|alternatingGroup.isSimpleGroup|tc-finite-drop-guarded
example : ∀ {α : Type u_1} [inst : DecidableEq α] , 5 ≤ Nat.card α → IsSimpleGroup ↥(alternatingGroup α) := by sorry

-- CANDIDATE v2-0074|IsPGroup.center_nontrivial|tc-group-to-divisionmonoid
example : ∀ {p : ℕ} {G : Type u_1} [inst : DivisionMonoid G],
  IsPGroup p G → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial G] [Finite G], Nontrivial ↥(Subgroup.center G) := by sorry
