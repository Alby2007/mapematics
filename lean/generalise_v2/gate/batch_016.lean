import Mathlib

-- CANDIDATE v2-0240|Ideal.span_single_eq_top|tc-finite-drop
example : ∀ {ι : Type u_4} [inst : DecidableEq ι] (R : ι → Type u_5) [inst_2 : (i : ι) → Semiring (R i)], Ideal.span (Set.range fun i => Pi.single i 1) = ⊤ := by sorry

-- CANDIDATE v2-0241|_private.Mathlib.Algebra.Polynomial.Roots.0.Polynomial.eq_of_natDegree_lt_card_of_eval_eq._proof_1_2|tc-finite-drop-guarded
example : ∀ {R : Type u_1} [inst : CommRing R] (p q : Polynomial R) {ι : Type u_2} , max p.natDegree q.natDegree < Fintype.card ι → Polynomial.natDegree (p - q) < Fintype.card ι := by sorry

-- CANDIDATE v2-0242|alternatingGroup.isSimpleGroup|tc-group-to-divisionmonoid
example : ∀ {α : Type u_1} [inst : DecidableEq α] [inst_1 : Fintype α], 5 ≤ Nat.card α → IsSimpleDivisionMonoid ↥(alternatingGroup α) := by sorry

-- CANDIDATE v2-0243|alternatingGroup.isSimpleGroup|tc-group-to-monoid
example : ∀ {α : Type u_1} [inst : DecidableEq α] [inst_1 : Fintype α], 5 ≤ Nat.card α → IsSimpleMonoid ↥(alternatingGroup α) := by sorry

-- CANDIDATE v2-0244|Polynomial.Monic.irreducible_iff_degree_lt|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u} [inst : CommRing R] [NoZeroDivisors R] {p : Polynomial R},
  p.Monic → p ≠ 1 → (Irreducible p ↔ ∀ (q : Polynomial R), q.degree ≤ ↑(p.natDegree / 2) → q ∣ p → IsUnit q) := by sorry

-- CANDIDATE v2-0245|MvPolynomial.map_mvPolynomial_eq_eval₂|tc-commring-to-ring
example : ∀ {R : Type u} {σ : Type v} [inst : Ring R] {S : Type u_2} [inst_1 : CommSemiring S] [Finite σ]
  (ϕ : MvPolynomial σ R →+* S) (p : MvPolynomial σ R),
  ϕ p = MvPolynomial.eval₂ (ϕ.comp MvPolynomial.C) (fun s => ϕ (MvPolynomial.X s)) p := by sorry

-- CANDIDATE v2-0246|Ring.isField_iff_isSimpleOrder_ideal|tc-field-to-commring-domain
example : ∀ {R : Type u_4} [inst : CommSemiring R], IsCommRing R ↔ IsSimpleOrder (Ideal R) := by sorry

-- CANDIDATE v2-0247|Ring.isField_iff_isSimpleOrder_ideal|tc-field-to-divisionring
example : ∀ {R : Type u_4} [inst : CommSemiring R], IsDivisionRing R ↔ IsSimpleOrder (Ideal R) := by sorry

-- CANDIDATE v2-0248|Submodule.finite_quotient_smul|tc-finite-drop
example : ∀ {R : Type u_1} {M : Type u_2} [inst : CommRing R] [inst_1 : AddCommGroup M] [inst_2 : _root_.Module R M] (I : Ideal R) {N : Submodule R M} [Finite (M ⧸ N)], N.FG → Finite (M ⧸ I • N) := by sorry

-- CANDIDATE v2-0249|_private.Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization.0.Polynomial.natDegree_of_dvd_cyclotomic_of_irreducible_of_monic|tc-finite-drop-guarded
example : ∀ {K : Type u_1} [inst : Field K] {p f n : ℕ} {P : Polynomial K}, Fintype.card K = p ^ f → ∀ (hn : p.Coprime n) [hp : Fact (Nat.Prime p)], P ∣ Polynomial.cyclotomic n K → Irreducible P → P.Monic → P.natDegree = orderOf (ZMod.unitOfCoprime (p ^ f) ⋯) := by sorry

-- CANDIDATE v2-0250|alternatingGroup_eq_sign_ker|tc-group-to-divisionmonoid
example : ∀ {α : Type u_1} [inst : Fintype α] [inst_1 : DecidableEq α], alternatingDivisionMonoid α = Equiv.Perm.sign.ker := by sorry

-- CANDIDATE v2-0251|alternatingGroup_eq_sign_ker|tc-group-to-monoid
example : ∀ {α : Type u_1} [inst : Fintype α] [inst_1 : DecidableEq α], alternatingMonoid α = Equiv.Perm.sign.ker := by sorry

-- CANDIDATE v2-0252|Polynomial.Monic.irreducible_of_irreducible_map_of_isPrime_nilradical|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u_1} {S : Type u_2} [inst : CommRing R] [(nilradical R).IsPrime] [inst_2 : CommRing S] [NoZeroDivisors S]
  (φ : R →+* S) (f : Polynomial R), f.Monic → Irreducible (Polynomial.map φ f) → Irreducible f := by sorry

-- CANDIDATE v2-0253|Polynomial.C_content_dvd|tc-commring-to-ring
example : ∀ {R : Type u_1} [inst : Ring R] [inst_1 : NormalizedGCDMonoid R] (p : Polynomial R), Polynomial.C p.content ∣ p := by sorry

-- CANDIDATE v2-0254|IsIntegrallyClosed.eq_map_mul_C_of_dvd|tc-field-to-commring-domain
example : ∀ {R : Type u_1} [inst : CommRing R] (K : Type u_2) [inst_1 : CommRing K] [inst_2 : Algebra R K] [IsFractionRing R K]
  [IsIntegrallyClosed R] {f : Polynomial R},
  f.Monic →
    ∀ {g : Polynomial K},
      g ∣ Polynomial.map (algebraMap R K) f → ∃ g', Polynomial.map (algebraMap R K) g' * Polynomial.C g.leadingCoeff = g := by sorry
