import Mathlib

-- @@v2-0189|Irreducible.not_isRoot_of_natDegree_ne_one|tc-commring-to-ring
example : ∀ {R : Type u} [inst : Ring R] {p : Polynomial R} [IsDomain R],
  Irreducible p → p.natDegree ≠ 1 → ∀ {x : R}, ¬p.IsRoot x := by sorry

-- @@v2-0196|Polynomial.Chebyshev.natDegree_T|tc-isdomain-to-nozerodivisors
example : ∀ (R : Type u_1) [inst : CommRing R] [NoZeroDivisors R] [NeZero 2] (n : ℤ), (Polynomial.Chebyshev.T R n).natDegree = n.natAbs := by sorry

-- @@v2-0204|Polynomial.Chebyshev.natDegree_U|tc-isdomain-to-nozerodivisors
example : ∀ (R : Type u_1) [inst : CommRing R] [NoZeroDivisors R] [NeZero 2] (n : ℤ),
  (Polynomial.Chebyshev.U R n).natDegree = (n + 1).natAbs - 1 := by sorry

-- @@v2-0212|Polynomial.Chebyshev.natDegree_U_natCast|tc-isdomain-to-nozerodivisors
example : ∀ (R : Type u_1) [inst : CommRing R] [NoZeroDivisors R] [NeZero 2] (n : ℕ), (Polynomial.Chebyshev.U R ↑n).natDegree = n := by sorry

-- @@v2-0213|IsPrimitiveRoot.minpoly_eq_cyclotomic_of_irreducible|tc-commring-to-ring
example : ∀ {K : Type u_2} [inst : Field K] {R : Type u_3} [inst_1 : Ring R] [IsDomain R] {μ : R} {n : ℕ}
  [inst_3 : Algebra K R],
  IsPrimitiveRoot μ n → Irreducible (Polynomial.cyclotomic n K) → ∀ [NeZero ↑n], Polynomial.cyclotomic n K = minpoly K μ := by sorry

-- @@v2-0220|Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u_1} [inst : CommRing R] (K : Type u_2) [inst_1 : Field K] [inst_2 : Algebra R K] [IsFractionRing R K]
  [NoZeroDivisors R] [IsGCDMonoid R] {p q : Polynomial R},
  p.IsPrimitive → (p ∣ q ↔ Polynomial.map (algebraMap R K) p ∣ Polynomial.map (algebraMap R K) q) := by sorry

-- @@v2-0221|Multiset.prod_X_sub_C_dvd_iff_le_roots|tc-commring-to-ring
example : ∀ {R : Type u} [inst : Ring R] [inst_1 : IsDomain R] {p : Polynomial R},
  p ≠ 0 → ∀ (s : Multiset R), (Multiset.map (fun a => Polynomial.X - Polynomial.C a) s).prod ∣ p ↔ s ≤ p.roots := by sorry

-- @@v2-0222|isSolvable_gal_minpoly|tc-field-to-commring-domain
example : ∀ {F : Type u_1} {E : Type u_2} [inst : CommRing F] [IsDomain F] [inst_1 : Field E] [inst_2 : Algebra F E] {x : E},
  x ∈ solvableByRad F E → Group.IsSolvable (minpoly F x).Gal := by sorry

-- @@v2-0228|Polynomial.IsPrimitive.dvd_of_fraction_map_dvd_fraction_map|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u_1} [inst : CommRing R] {K : Type u_2} [inst_1 : Field K] [inst_2 : Algebra R K] [IsFractionRing R K]
  [NoZeroDivisors R] [IsGCDMonoid R] {p q : Polynomial R},
  p.IsPrimitive → Polynomial.map (algebraMap R K) p ∣ Polynomial.map (algebraMap R K) q → p ∣ q := by sorry

-- @@v2-0230|minpoly.degree_dvd|tc-field-to-commring-domain
example : ∀ {K : Type u} [inst : CommRing K] [IsDomain K] {L : Type u_3} [inst_1 : Field L] [inst_2 : Algebra K L] {x : L},
  IsIntegral K x → (minpoly K x).natDegree ∣ Module.finrank K L := by sorry

-- @@v2-0232|Ideal.quotientInfToPiQuotient_surj|tc-finite-drop
example : ∀ {R : Type u_2} [inst : CommRing R] {ι : Type u_3} {I : ι → Ideal R}, Pairwise (Function.onFun IsCoprime I) → Function.Surjective ⇑(Ideal.quotientInfToPiQuotient I) := by sorry

-- @@v2-0234|Sylow.exists_subgroup_card_pow_prime|tc-group-to-divisionmonoid
example : ∀ {G : Type u} [inst : DivisionMonoid G] [Finite G] (p : ℕ) {n : ℕ} [Fact (Nat.Prime p)],
  p ^ n ∣ Nat.card G → ∃ K, Nat.card ↥K = p ^ n := by sorry

-- @@v2-0235|Sylow.exists_subgroup_card_pow_prime|tc-group-to-monoid
example : ∀ {G : Type u} [inst : Monoid G] [Finite G] (p : ℕ) {n : ℕ} [Fact (Nat.Prime p)],
  p ^ n ∣ Nat.card G → ∃ K, Nat.card ↥K = p ^ n := by sorry

-- @@v2-0236|Polynomial.IsPrimitive.irreducible_of_irreducible_map_of_injective|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u_1} [inst : CommRing R] {S : Type u_2} [inst_1 : CommRing S] [NoZeroDivisors S] {φ : R →+* S},
  Function.Injective ⇑φ → ∀ {f : Polynomial R}, f.IsPrimitive → Irreducible (Polynomial.map φ f) → Irreducible f := by sorry

-- @@v2-0237|MvPolynomial.ker_eval₂Hom_universalFactorizationMap|tc-commring-to-ring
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
