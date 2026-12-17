import Mathlib

-- CANDIDATE v2-0075|IsPGroup.center_nontrivial|tc-group-to-monoid
example : ∀ {p : ℕ} {G : Type u_1} [inst : Monoid G],
  IsPGroup p G → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial G] [Finite G], Nontrivial ↥(Subgroup.center G) := by sorry

-- CANDIDATE v2-0076|Polynomial.irreducible_of_eisenstein_criterion|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u_1} [inst : CommRing R] [NoZeroDivisors R] {f : Polynomial R} {P : Ideal R},
  P.IsPrime →
    f.leadingCoeff ∉ P →
      (∀ (n : ℕ), ↑n < f.degree → f.coeff n ∈ P) → 0 < f.degree → f.coeff 0 ∉ P ^ 2 → f.IsPrimitive → Irreducible f := by sorry

-- CANDIDATE v2-0077|Ideal.Quotient.factorₐ_refl|rw-ideal-twosided
example : ∀ {R : Type u_5} {A : Type u_6} [inst : Ring R] [inst_1 : CommRing A] [inst_2 : Algebra R A] (I : Ideal A) [I.IsTwoSided],
  Ideal.Quotient.factorₐ R ⋯ = AlgHom.id R (A ⧸ I) := by sorry

-- CANDIDATE v2-0078|Polynomial.card_roots_map_le_degree|rw-roots-to-evalset
example : ∀ {A : Type u_3} {B : Type u_4} [inst : Semiring A] [inst_1 : Ring B] {f : A →+* B}
 (p : Polynomial A), p ≠ 0 → ↑(Polynomial.map f p).roots.card ≤ p.degree := by sorry

-- CANDIDATE v2-0079|Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime|tc-commgroup-to-group
example : ∀ {R : Type u} {M : Type w} [inst : CommRing R] [inst_1 : AddGroup M] [inst_2 : _root_.Module R M] (f : M →ₗ[R] M)
  {p q : Polynomial R},
  IsCoprime p q → ((Polynomial.aeval f) p).ker ⊔ ((Polynomial.aeval f) q).ker = ((Polynomial.aeval f) (p * q)).ker := by sorry

-- CANDIDATE v2-0080|Polynomial.irreducible_of_eisenstein_criterion|tc-commring-to-ring
example : ∀ {R : Type u_1} [inst : Ring R] [IsDomain R] {f : Polynomial R} {P : Ideal R},
  P.IsPrime →
    f.leadingCoeff ∉ P →
      (∀ (n : ℕ), ↑n < f.degree → f.coeff n ∈ P) → 0 < f.degree → f.coeff 0 ∉ P ^ 2 → f.IsPrimitive → Irreducible f := by sorry

-- CANDIDATE v2-0081|FiniteField.isSplittingField_of_card_eq|tc-field-to-commring-domain
example : ∀ (p : ℕ) [h_prime : Fact (Nat.Prime p)] (n : ℕ) {K : Type u_1} [inst : CommRing K] [inst_1 : Fintype K]
  [inst_2 : Algebra (ZMod p) K],
  Fintype.card K = p ^ n → Polynomial.IsSplittingField (ZMod p) K (Polynomial.X ^ p ^ n - Polynomial.X) := by sorry

-- CANDIDATE v2-0082|FiniteField.isSplittingField_of_card_eq|tc-field-to-divisionring
example : ∀ (p : ℕ) [h_prime : Fact (Nat.Prime p)] (n : ℕ) {K : Type u_1} [inst : DivisionRing K] [inst_1 : Fintype K]
  [inst_2 : Algebra (ZMod p) K],
  Fintype.card K = p ^ n → Polynomial.IsSplittingField (ZMod p) K (Polynomial.X ^ p ^ n - Polynomial.X) := by sorry

-- CANDIDATE v2-0083|FiniteField.nonempty_algHom_iff_finrank_dvd|tc-finite-drop
example : ∀ {F : Type u_3} {K : Type u_4} {L : Type u_5} [inst : Field F] [inst_1 : Field K] [inst_2 : Algebra F K] [inst_3 : Field L] [inst_4 : Algebra F L] , Nonempty (K →ₐ[F] L) ↔ Module.finrank F K ∣ Module.finrank F L := by sorry

-- CANDIDATE v2-0084|card_sylow_modEq_one|tc-finite-drop-guarded
example : ∀ (p : ℕ) (G : Type u_1) [inst : Group G] [Fact (Nat.Prime p)] , Nat.card (Sylow p G) ≡ 1 [MOD p] := by sorry

-- CANDIDATE v2-0085|IsPGroup.exists_card_eq|tc-group-to-divisionmonoid
example : ∀ {p : ℕ} {G : Type u_1} [inst : DivisionMonoid G] [Fact (Nat.Prime p)] [Finite G], IsPGroup p G → ∃ n, Nat.card G = p ^ n := by sorry

-- CANDIDATE v2-0086|IsPGroup.exists_card_eq|tc-group-to-monoid
example : ∀ {p : ℕ} {G : Type u_1} [inst : Monoid G] [Fact (Nat.Prime p)] [Finite G], IsPGroup p G → ∃ n, Nat.card G = p ^ n := by sorry

-- CANDIDATE v2-0087|den_dvd_of_is_root|tc-isdomain-to-nozerodivisors
example : ∀ {A : Type u_1} {K : Type u_2} [inst : CommRing A] [inst_1 : NoZeroDivisors A] [inst_2 : UniqueFactorizationMonoid A]
  [inst_3 : Field K] [inst_4 : Algebra A K] [inst_5 : IsFractionRing A K] {p : Polynomial A} {r : K},
  (Polynomial.aeval r) p = 0 → ↑(IsFractionRing.den A r) ∣ p.leadingCoeff := by sorry

-- CANDIDATE v2-0088|Ideal.Quotient.isUnit_mk_pow_iff_isUnit_mk|rw-ideal-twosided
example : ∀ {S : Type u_1} [inst : Ring S] (I : Ideal S) [I.IsTwoSided] {x : S} {n : ℕ},
  n ≠ 0 → (IsUnit ((Ideal.Quotient.mk (I ^ n)) x) ↔ IsUnit ((Ideal.Quotient.mk I) x)) := by sorry

-- CANDIDATE v2-0089|Polynomial.card_roots_map_le_natDegree|rw-roots-to-evalset
example : ∀ {A : Type u_3} {B : Type u_4} [inst : Semiring A] [inst_1 : Ring B] {f : A →+* B}
 (p : Polynomial A), (Polynomial.map f p).roots.card ≤ p.natDegree := by sorry
