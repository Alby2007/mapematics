import Mathlib

-- CANDIDATE v2-0436|Polynomial.degree_pos_of_irreducible|tc-field-to-divisionring
example : ∀ {R : Type u} [inst : DivisionRing R] {p : Polynomial R}, Irreducible p → 0 < p.degree := by
  exact?

-- CANDIDATE v2-0333|Polynomial.IsRoot.mul_div_eq|tc-field-to-commring-domain
example : ∀ {R : Type u} {a : R} [inst : CommRing R] {p : Polynomial R},
  p.IsRoot a → (Polynomial.X - Polynomial.C a) * (p / (Polynomial.X - Polynomial.C a)) = p := by
  exact?

-- CANDIDATE v2-0010|Ideal.Quotient.isDomain_iff_prime|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u_3} [inst : Ring R] (I : Ideal R) [inst_1 : I.IsTwoSided], NoZeroDivisors (R ⧸ I) ↔ I.IsPrime := by
  exact?

-- CANDIDATE v2-0043|Polynomial.IsEisensteinAt.irreducible|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u} [inst : CommRing R] [NoZeroDivisors R] {𝓟 : Ideal R} {f : Polynomial R},
  f.IsEisensteinAt 𝓟 → 𝓟.IsPrime → f.IsPrimitive → 0 < f.natDegree → Irreducible f := by
  exact?

-- CANDIDATE v2-0237|MvPolynomial.ker_eval₂Hom_universalFactorizationMap|tc-commring-to-ring
example : ∀ (R : Type u_1) [inst : Ring R] (n m k : ℕ) (hn : n = m + k),
  RingHom.ker
      (MvPolynomial.eval₂Hom (↑(MvPolynomial.universalFactorizationMap R n m k hn))
        (Sum.elim (fun x => MvPolynomial.X x ⊗ₜ[R] 1) fun x => 1 ⊗ₜ[R] MvPolynomial.X x)) =
    Ideal.span
      (Set.range fun i =>
        MvPolynomial.C (MvPolynomial.X i) -
          (MvPolynomial.map MvPolynomial.C)
            ((MvPolynomial.tensorEquivSum R (Fin m) (Fin k) R)
              ((MvPolynomial.universalFactorizationMap R n m k hn) (MvPolynomial.X i)))) := by
  exact?

-- CANDIDATE v2-0213|IsPrimitiveRoot.minpoly_eq_cyclotomic_of_irreducible|tc-commring-to-ring
example : ∀ {K : Type u_2} [inst : Field K] {R : Type u_3} [inst_1 : Ring R] [IsDomain R] {μ : R} {n : ℕ}
  [inst_3 : Algebra K R],
  IsPrimitiveRoot μ n → Irreducible (Polynomial.cyclotomic n K) → ∀ [NeZero ↑n], Polynomial.cyclotomic n K = minpoly K μ := by
  exact?

-- CANDIDATE v2-0039|IsPGroup.center_nontrivial|tc-finite-drop
example : ∀ {p : ℕ} {G : Type u_1} [inst : Group G], IsPGroup p G → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial G] , Nontrivial ↥(Subgroup.center G) := by
  exact?

-- CANDIDATE v2-0071|FiniteField.card|tc-field-to-divisionring
example : ∀ (K : Type u_1) [inst : DivisionRing K] [inst_1 : Fintype K] (p : ℕ) [CharP K p], ∃ n, Nat.Prime p ∧ Fintype.card K = p ^ ↑n := by
  exact?

-- CANDIDATE v2-0098|num_dvd_of_is_root|tc-isdomain-to-nozerodivisors
example : ∀ {A : Type u_1} {K : Type u_2} [inst : CommRing A] [inst_1 : NoZeroDivisors A] [inst_2 : UniqueFactorizationMonoid A]
  [inst_3 : Field K] [inst_4 : Algebra A K] [inst_5 : IsFractionRing A K] {p : Polynomial A} {r : K},
  (Polynomial.aeval r) p = 0 → IsFractionRing.num A r ∣ p.coeff 0 := by
  exact?

-- CANDIDATE v2-0235|Sylow.exists_subgroup_card_pow_prime|tc-group-to-monoid
example : ∀ {G : Type u} [inst : Monoid G] [Finite G] (p : ℕ) {n : ℕ} [Fact (Nat.Prime p)],
  p ^ n ∣ Nat.card G → ∃ K, Nat.card ↥K = p ^ n := by
  exact?
