import Mathlib

-- CANDIDATE v2-0135|minpoly.monic|tc-commring-to-ring
example : ∀ {A : Type u_1} {B : Type u_2} [inst : Ring A] [inst_1 : Ring B] [inst_2 : Algebra A B] {x : B},
  IsIntegral A x → (minpoly A x).Monic := by sorry

-- CANDIDATE v2-0136|IntermediateField.adjoin.finrank|tc-field-to-commring-domain
example : ∀ {K : Type u} [inst : CommRing K] {L : Type u_3} [inst_1 : Field L] [inst_2 : Algebra K L] {x : L},
  IsIntegral K x → Module.finrank K ↥K⟮x⟯ = (minpoly K x).natDegree := by sorry

-- CANDIDATE v2-0137|IntermediateField.adjoin.finrank|tc-field-to-divisionring
example : ∀ {K : Type u} [inst : DivisionRing K] {L : Type u_3} [inst_1 : Field L] [inst_2 : Algebra K L] {x : L},
  IsIntegral K x → Module.finrank K ↥K⟮x⟯ = (minpoly K x).natDegree := by sorry

-- CANDIDATE v2-0138|Equiv.Perm.sign_prod_list_swap|tc-finite-drop
example : ∀ {α : Type u} [inst : DecidableEq α] {l : List (Equiv.Perm α)}, (∀ g ∈ l, g.IsSwap) → Equiv.Perm.sign l.prod = (-1) ^ l.length := by sorry

-- CANDIDATE v2-0139|Equiv.Perm.closure_prime_cycle_swap|tc-finite-drop-guarded
example : ∀ {α : Type u_1} [inst : DecidableEq α] {σ τ : Equiv.Perm α}, Nat.Prime (Fintype.card α) → σ.IsCycle → σ.support = Finset.univ → τ.IsSwap → Subgroup.closure {σ, τ} = ⊤ := by sorry

-- CANDIDATE v2-0140|MulAction.card_orbit_mul_card_stabilizer_eq_card_group|tc-group-to-divisionmonoid
example : ∀ (G : Type u) {X : Type v} [inst : DivisionMonoid G] [inst_1 : MulAction G X] (b : X) [inst_2 : Fintype G]
  [inst_3 : Fintype ↑(MulAction.orbit G b)] [inst_4 : Fintype ↥(MulAction.stabilizer G b)],
  Fintype.card ↑(MulAction.orbit G b) * Fintype.card ↥(MulAction.stabilizer G b) = Fintype.card G := by sorry

-- CANDIDATE v2-0141|MulAction.card_orbit_mul_card_stabilizer_eq_card_group|tc-group-to-monoid
example : ∀ (G : Type u) {X : Type v} [inst : Monoid G] [inst_1 : MulAction G X] (b : X) [inst_2 : Fintype G]
  [inst_3 : Fintype ↑(MulAction.orbit G b)] [inst_4 : Fintype ↥(MulAction.stabilizer G b)],
  Fintype.card ↑(MulAction.orbit G b) * Fintype.card ↥(MulAction.stabilizer G b) = Fintype.card G := by sorry

-- CANDIDATE v2-0142|Irreducible.not_isRoot_of_natDegree_ne_one|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u} [inst : CommRing R] {p : Polynomial R} [NoZeroDivisors R],
  Irreducible p → p.natDegree ≠ 1 → ∀ {x : R}, ¬p.IsRoot x := by sorry

-- CANDIDATE v2-0143|Ring.HasFiniteQuotients.finiteQuotient|rw-ideal-twosided
example : ∀ {R : Type u_1} {inst : Ring R} [self : Ring.HasFiniteQuotients R] {I : Ideal R} [I.IsTwoSided], I ≠ ⊥ → Finite (R ⧸ I) := by sorry

-- CANDIDATE v2-0144|Polynomial.roots_map_of_injective_of_card_eq_natDegree|rw-roots-to-evalset
example : ∀ {A : Type u_1} {B : Type u_2} [inst : Ring A] [inst_1 : CommRing B] [inst_3 : IsDomain B]
 {p : Polynomial A} {f : A →+* B},
 Function.Injective ⇑f → (Set.ncard {x | Polynomial.eval x p = 0}) = p.natDegree → Multiset.map (⇑f) p.roots = (Polynomial.map f p).roots := by sorry

-- CANDIDATE v2-0145|Algebra.exists_aeval_invOf_eq_zero_of_idealMap_adjoin_sup_span_eq_top|tc-commring-to-ring
example : ∀ {R : Type u_1} {S : Type u_2} [inst : Ring R] [inst_1 : CommRing S] [inst_2 : Algebra R S] (x : S) (I : Ideal R),
  I ≠ ⊤ →
    ∀ [inst_3 : Invertible x],
      Ideal.map (algebraMap R ↥R[x]) I ⊔ Ideal.span {⟨x, ⋯⟩} = ⊤ →
        ∃ p, p.leadingCoeff - 1 ∈ I ∧ (Polynomial.aeval ⅟x) p = 0 := by sorry

-- CANDIDATE v2-0146|IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic|tc-field-to-commring-domain
example : ∀ {k : Type u_1} {K : Type u_2} [inst : CommRing k] [inst_1 : Field K] [IsAlgClosed k] [inst_3 : Algebra k K]
  (L : IntermediateField k K) [Algebra.IsAlgebraic k ↥L], L = ⊥ := by sorry

-- CANDIDATE v2-0147|IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic|tc-field-to-divisionring
example : ∀ {k : Type u_1} {K : Type u_2} [inst : DivisionRing k] [inst_1 : Field K] [IsAlgClosed k] [inst_3 : Algebra k K]
  (L : IntermediateField k K) [Algebra.IsAlgebraic k ↥L], L = ⊥ := by sorry

-- CANDIDATE v2-0148|Equiv.Perm.sign_surjective|tc-finite-drop
example : ∀ (α : Type u) [inst : DecidableEq α] [Nontrivial α], Function.Surjective ⇑Equiv.Perm.sign := by sorry

-- CANDIDATE v2-0149|FiniteField.card|tc-finite-drop-guarded
example : ∀ (K : Type u_1) [inst : Field K] (p : ℕ) [CharP K p], ∃ n, Nat.Prime p ∧ Fintype.card K = p ^ ↑n := by sorry
