import Mathlib

-- CANDIDATE v2-0225|Polynomial.natDegree_of_dvd_cyclotomic_of_irreducible|tc-finite-drop-guarded
example : ∀ {K : Type u_1} [inst : Field K] {p f n : ℕ} {P : Polynomial K}, Fintype.card K = p ^ f → ∀ (hn : p.Coprime n) [hp : Fact (Nat.Prime p)], P ∣ Polynomial.cyclotomic n K → Irreducible P → P.natDegree = orderOf (ZMod.unitOfCoprime (p ^ f) ⋯) := by sorry

-- CANDIDATE v2-0226|Sylow.card_dvd_index|tc-group-to-divisionmonoid
example : ∀ {p : ℕ} {G : Type u_1} [inst : DivisionMonoid G] [Fact (Nat.Prime p)] [Finite (Sylow p G)] (P : Sylow p G),
  Nat.card (Sylow p G) ∣ (↑P).index := by sorry

-- CANDIDATE v2-0227|Sylow.card_dvd_index|tc-group-to-monoid
example : ∀ {p : ℕ} {G : Type u_1} [inst : Monoid G] [Fact (Nat.Prime p)] [Finite (Sylow p G)] (P : Sylow p G),
  Nat.card (Sylow p G) ∣ (↑P).index := by sorry

-- CANDIDATE v2-0228|Polynomial.IsPrimitive.dvd_of_fraction_map_dvd_fraction_map|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u_1} [inst : CommRing R] {K : Type u_2} [inst_1 : Field K] [inst_2 : Algebra R K] [IsFractionRing R K]
  [NoZeroDivisors R] [IsGCDMonoid R] {p q : Polynomial R},
  p.IsPrimitive → Polynomial.map (algebraMap R K) p ∣ Polynomial.map (algebraMap R K) q → p ∣ q := by sorry

-- CANDIDATE v2-0229|MvPolynomial.eval₂_C_mk_eq_zero|tc-commring-to-ring
example : ∀ {R : Type u_1} {σ : Type u_2} [inst : Ring R] {I : Ideal R} {a : MvPolynomial σ R},
  a ∈ Ideal.map MvPolynomial.C I →
    (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Ideal.Quotient.mk I)) MvPolynomial.X) a = 0 := by sorry

-- CANDIDATE v2-0230|minpoly.degree_dvd|tc-field-to-commring-domain
example : ∀ {K : Type u} [inst : CommRing K] {L : Type u_3} [inst_1 : Field L] [inst_2 : Algebra K L] {x : L},
  IsIntegral K x → (minpoly K x).natDegree ∣ Module.finrank K L := by sorry

-- CANDIDATE v2-0231|minpoly.degree_dvd|tc-field-to-divisionring
example : ∀ {K : Type u} [inst : DivisionRing K] {L : Type u_3} [inst_1 : Field L] [inst_2 : Algebra K L] {x : L},
  IsIntegral K x → (minpoly K x).natDegree ∣ Module.finrank K L := by sorry

-- CANDIDATE v2-0232|Ideal.quotientInfToPiQuotient_surj|tc-finite-drop
example : ∀ {R : Type u_2} [inst : CommRing R] {ι : Type u_3} {I : ι → Ideal R}, Pairwise (Function.onFun IsCoprime I) → Function.Surjective ⇑(Ideal.quotientInfToPiQuotient I) := by sorry

-- CANDIDATE v2-0233|Polynomial.natDegree_of_mem_normalizedFactors_cyclotomic|tc-finite-drop-guarded
example : ∀ {K : Type u_1} [inst : Field K] {p f n : ℕ} {P : Polynomial K}, Fintype.card K = p ^ f → ∀ (hn : p.Coprime n) [hp : Fact (Nat.Prime p)] [inst_2 : DecidableEq K], P ∈ UniqueFactorizationMonoid.normalizedFactors (Polynomial.cyclotomic n K) → P.natDegree = orderOf (ZMod.unitOfCoprime (p ^ f) ⋯) := by sorry

-- CANDIDATE v2-0234|Sylow.exists_subgroup_card_pow_prime|tc-group-to-divisionmonoid
example : ∀ {G : Type u} [inst : DivisionMonoid G] [Finite G] (p : ℕ) {n : ℕ} [Fact (Nat.Prime p)],
  p ^ n ∣ Nat.card G → ∃ K, Nat.card ↥K = p ^ n := by sorry

-- CANDIDATE v2-0235|Sylow.exists_subgroup_card_pow_prime|tc-group-to-monoid
example : ∀ {G : Type u} [inst : Monoid G] [Finite G] (p : ℕ) {n : ℕ} [Fact (Nat.Prime p)],
  p ^ n ∣ Nat.card G → ∃ K, Nat.card ↥K = p ^ n := by sorry

-- CANDIDATE v2-0236|Polynomial.IsPrimitive.irreducible_of_irreducible_map_of_injective|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u_1} [inst : CommRing R] {S : Type u_2} [inst_1 : CommRing S] [NoZeroDivisors S] {φ : R →+* S},
  Function.Injective ⇑φ → ∀ {f : Polynomial R}, f.IsPrimitive → Irreducible (Polynomial.map φ f) → Irreducible f := by sorry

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
              ((MvPolynomial.universalFactorizationMap R n m k hn) (MvPolynomial.X i)))) := by sorry

-- CANDIDATE v2-0238|minpoly.dvd|tc-field-to-commring-domain
example : ∀ (A : Type u_1) {B : Type u_2} [inst : CommRing A] [inst_1 : Ring B] [inst_2 : Algebra A B] (x : B) {p : Polynomial A},
  (Polynomial.aeval x) p = 0 → minpoly A x ∣ p := by sorry

-- CANDIDATE v2-0239|minpoly.dvd|tc-field-to-divisionring
example : ∀ (A : Type u_1) {B : Type u_2} [inst : DivisionRing A] [inst_1 : Ring B] [inst_2 : Algebra A B] (x : B) {p : Polynomial A},
  (Polynomial.aeval x) p = 0 → minpoly A x ∣ p := by sorry
