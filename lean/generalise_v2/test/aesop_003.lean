import Mathlib

-- CANDIDATE v2-0468|Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime|tc-group-to-monoid
example : ∀ {R : Type u} {M : Type w} [inst : CommRing R] [inst_1 : AddCommMonoid M] [inst_2 : _root_.Module R M] (f : M →ₗ[R] M)
  {p q : Polynomial R},
  IsCoprime p q → ((Polynomial.aeval f) p).ker ⊔ ((Polynomial.aeval f) q).ker = ((Polynomial.aeval f) (p * q)).ker := by
  aesop?

-- CANDIDATE v2-0334|Polynomial.IsRoot.mul_div_eq|tc-field-to-divisionring
example : ∀ {R : Type u} {a : R} [inst : DivisionRing R] {p : Polynomial R},
  p.IsRoot a → (Polynomial.X - Polynomial.C a) * (p / (Polynomial.X - Polynomial.C a)) = p := by
  aesop?

-- CANDIDATE v2-0337|Polynomial.aroots_monomial|tc-isdomain-to-nozerodivisors
example : ∀ {S : Type v} {T : Type w} [inst : CommRing T] [NoZeroDivisors T] [inst_2 : CommRing S] [inst_3 : IsDomain S]
  [inst_4 : Algebra T S] [Module.IsTorsionFree T S] {a : T},
  a ≠ 0 → ∀ (n : ℕ), ((Polynomial.monomial n) a).aroots S = n • {0} := by
  aesop?

-- CANDIDATE v2-0326|Polynomial.Chebyshev.U_eval_neg|tc-commring-to-ring
example : ∀ (R : Type u_1) [inst : Ring R] (n : ℕ) (x : R),
  Polynomial.eval (-x) (Polynomial.Chebyshev.U R ↑n) =
    ↑↑(↑n).negOnePow * Polynomial.eval x (Polynomial.Chebyshev.U R ↑n) := by
  aesop?

-- CANDIDATE v2-0181|Irreducible.isRoot_eq_bot_of_natDegree_ne_one|tc-commring-to-ring
example : ∀ {R : Type u} [inst : Ring R] {p : Polynomial R} [IsDomain R], Irreducible p → p.natDegree ≠ 1 → p.IsRoot = ⊥ := by
  aesop?

-- CANDIDATE v2-0150|MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group|tc-group-to-divisionmonoid
example : ∀ (G : Type u) (X : Type v) [inst : DivisionMonoid G] [inst_1 : MulAction G X] [inst_2 : Fintype G]
  [inst_3 : (g : G) → Fintype ↑(MulAction.fixedBy X g)] [inst_4 : Fintype (Quotient (MulAction.orbitRel G X))],
  ∑ g, Fintype.card ↑(MulAction.fixedBy X g) = Fintype.card (Quotient (MulAction.orbitRel G X)) * Fintype.card G := by
  aesop?

-- CANDIDATE v2-0221|Multiset.prod_X_sub_C_dvd_iff_le_roots|tc-commring-to-ring
example : ∀ {R : Type u} [inst : Ring R] [inst_1 : IsDomain R] {p : Polynomial R},
  p ≠ 0 → ∀ (s : Multiset R), (Multiset.map (fun a => Polynomial.X - Polynomial.C a) s).prod ∣ p ↔ s ≤ p.roots := by
  aesop?

-- CANDIDATE v2-0441|Polynomial.div.eq_1|tc-field-to-commring-domain
example : ∀ {R : Type u} [inst : CommRing R] (p q : Polynomial R),
  p.div q = Polynomial.C q.leadingCoeff⁻¹ * (p /ₘ (q * Polynomial.C q.leadingCoeff⁻¹)) := by
  aesop?

-- CANDIDATE v2-0075|IsPGroup.center_nontrivial|tc-group-to-monoid
example : ∀ {p : ℕ} {G : Type u_1} [inst : Monoid G],
  IsPGroup p G → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial G] [Finite G], Nontrivial ↥(Subgroup.center G) := by
  aesop?

-- CANDIDATE v2-0385|Polynomial.associated_of_dvd_of_natDegree_le_of_leadingCoeff|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u} [inst : CommRing R] [NoZeroDivisors R] {p q : Polynomial R},
  p ∣ q → q.natDegree ≤ p.natDegree → q.leadingCoeff ∣ p.leadingCoeff → Associated p q := by
  aesop?
