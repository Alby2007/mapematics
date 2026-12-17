import Mathlib

-- @@v2-0238|minpoly.dvd|tc-field-to-commring-domain
example : ∀ (A : Type u_1) {B : Type u_2} [inst : CommRing A] [IsDomain A] [inst_1 : Ring B] [inst_2 : Algebra A B] (x : B) {p : Polynomial A},
  (Polynomial.aeval x) p = 0 → minpoly A x ∣ p := by sorry

-- @@v2-0244|Polynomial.Monic.irreducible_iff_degree_lt|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u} [inst : CommRing R] [NoZeroDivisors R] {p : Polynomial R},
  p.Monic → p ≠ 1 → (Irreducible p ↔ ∀ (q : Polynomial R), q.degree ≤ ↑(p.natDegree / 2) → q ∣ p → IsUnit q) := by sorry

-- @@v2-0245|MvPolynomial.map_mvPolynomial_eq_eval₂|tc-commring-to-ring
example : ∀ {R : Type u} {σ : Type v} [inst : Ring R] {S : Type u_2} [inst_1 : CommSemiring S] [Finite σ]
  (ϕ : MvPolynomial σ R →+* S) (p : MvPolynomial σ R),
  ϕ p = MvPolynomial.eval₂ (ϕ.comp MvPolynomial.C) (fun s => ϕ (MvPolynomial.X s)) p := by sorry

-- @@v2-0248|Submodule.finite_quotient_smul|tc-finite-drop
example : ∀ {R : Type u_1} {M : Type u_2} [inst : CommRing R] [inst_1 : AddCommGroup M] [inst_2 : _root_.Module R M] (I : Ideal R) {N : Submodule R M} [Finite (M ⧸ N)], N.FG → Finite (M ⧸ I • N) := by sorry

-- @@v2-0252|Polynomial.Monic.irreducible_of_irreducible_map_of_isPrime_nilradical|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u_1} {S : Type u_2} [inst : CommRing R] [(nilradical R).IsPrime] [inst_2 : CommRing S] [NoZeroDivisors S]
  (φ : R →+* S) (f : Polynomial R), f.Monic → Irreducible (Polynomial.map φ f) → Irreducible f := by sorry

-- @@v2-0254|IsIntegrallyClosed.eq_map_mul_C_of_dvd|tc-field-to-commring-domain
example : ∀ {R : Type u_1} [inst : CommRing R] (K : Type u_2) [inst_1 : CommRing K] [IsDomain K] [inst_2 : Algebra R K] [IsFractionRing R K]
  [IsIntegrallyClosed R] {f : Polynomial R},
  f.Monic →
    ∀ {g : Polynomial K},
      g ∣ Polynomial.map (algebraMap R K) f → ∃ g', Polynomial.map (algebraMap R K) g' * Polynomial.C g.leadingCoeff = g := by sorry

-- @@v2-0256|Submodule.index_smul_le|tc-finite-drop
example : ∀ {R : Type u_1} {M : Type u_2} [inst : CommRing R] [inst_1 : AddCommGroup M] [inst_2 : _root_.Module R M] (I : Ideal R) {N : Submodule R M} (s : Finset M), Submodule.span R ↑s = N → (I • N).toAddSubgroup.index ≤ (Submodule.toAddSubgroup I).index ^ s.card * N.toAddSubgroup.index := by sorry

-- @@v2-0259|Polynomial.Monic.isUnit_leadingCoeff_of_dvd|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u} [inst : CommRing R] [NoZeroDivisors R] {a p : Polynomial R}, p.Monic → a ∣ p → IsUnit a.leadingCoeff := by sorry

-- @@v2-0261|IsPrimitiveRoot.minpoly_dvd_cyclotomic|tc-field-to-commring-domain
example : ∀ {n : ℕ} {K : Type u_2} [inst : CommRing K] [IsDomain K] {μ : K},
  IsPrimitiveRoot μ n → 0 < n → ∀ [CharZero K], minpoly ℤ μ ∣ Polynomial.cyclotomic n ℤ := by sorry

-- @@v2-0262|IsPrimitiveRoot.minpoly_dvd_cyclotomic|tc-field-to-divisionring
example : ∀ {n : ℕ} {K : Type u_2} [inst : DivisionRing K] {μ : K},
  IsPrimitiveRoot μ n → 0 < n → ∀ [CharZero K], minpoly ℤ μ ∣ Polynomial.cyclotomic n ℤ := by sorry

-- @@v2-0263|exists_prime_orderOf_dvd_card|tc-group-to-divisionmonoid
example : ∀ {G : Type u_3} [inst : DivisionMonoid G] [inst_1 : Fintype G] (p : ℕ) [hp : Fact (Nat.Prime p)],
  p ∣ Fintype.card G → ∃ x, orderOf x = p := by sorry

-- @@v2-0264|exists_prime_orderOf_dvd_card|tc-group-to-monoid
example : ∀ {G : Type u_3} [inst : Monoid G] [inst_1 : Fintype G] (p : ℕ) [hp : Fact (Nat.Prime p)],
  p ∣ Fintype.card G → ∃ x, orderOf x = p := by sorry

-- @@v2-0265|Polynomial.Monic.roots_map_of_card_eq_natDegree|tc-isdomain-to-nozerodivisors
example : ∀ {A : Type u_1} {B : Type u_2} [inst : CommRing A] [inst_1 : CommRing B] [inst_2 : NoZeroDivisors A] [inst_3 : IsDomain B]
  {p : Polynomial A},
  p.Monic → ∀ (f : A →+* B), p.roots.card = p.natDegree → Multiset.map (⇑f) p.roots = (Polynomial.map f p).roots := by sorry

-- @@v2-0267|IsPrimitiveRoot.minpoly_eq_cyclotomic_of_irreducible|tc-field-to-commring-domain
example : ∀ {K : Type u_2} [inst : CommRing K] [IsDomain K] {R : Type u_3} [inst_1 : CommRing R] [IsDomain R] {μ : R} {n : ℕ}
  [inst_3 : Algebra K R],
  IsPrimitiveRoot μ n → Irreducible (Polynomial.cyclotomic n K) → ∀ [NeZero ↑n], Polynomial.cyclotomic n K = minpoly K μ := by sorry

-- @@v2-0269|isCyclic_of_prime_card|tc-group-to-divisionmonoid
example : ∀ {α : Type u_1} [inst : DivisionMonoid α] {p : ℕ} [hp : Fact (Nat.Prime p)], Nat.card α = p → IsCyclic α := by sorry
