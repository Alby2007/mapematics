import Mathlib

-- @@Irreducible.isRoot_eq_bot_of_natDegree_ne_one|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type*} [inst : CommRing R] {p : Polynomial R} [NoZeroDivisors R], Irreducible p → p.natDegree ≠ 1 → p.IsRoot = ⊥ := by sorry

-- @@Irreducible.not_isRoot_of_natDegree_ne_one|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type*} [inst : CommRing R] {p : Polynomial R} [NoZeroDivisors R],
    Irreducible p → p.natDegree ≠ 1 → ∀ {x : R}, ¬p.IsRoot x := by sorry

-- @@IsIdempotentElem.ker_toSpanSingleton_eq_span|tc-commring-to-ring
example : ∀ {R : Type*} [inst : Ring R] {e : R},
    IsIdempotentElem e → (LinearMap.toSpanSingleton R R e).ker = Ideal.span {1 - e} := by sorry

-- @@IsIdempotentElem.ker_toSpanSingleton_one_sub_eq_span|tc-commring-to-ring
example : ∀ {R : Type*} [inst : Ring R] {e : R},
    IsIdempotentElem e → (LinearMap.toSpanSingleton R R (1 - e)).ker = Ideal.span {e} := by sorry

-- @@IsIntegrallyClosed.eq_map_mul_C_of_dvd|tc-field-to-divisionring
example : ∀ {R : Type*} [inst : CommRing R] (K : Type*) [inst_1 : DivisionRing K] [inst_2 : Algebra R K] [IsFractionRing R K]
    [IsIntegrallyClosed R] {f : Polynomial R},
    f.Monic →
      ∀ {g : Polynomial K},
        g ∣ Polynomial.map (algebraMap R K) f → ∃ g', Polynomial.map (algebraMap R K) g' * Polynomial.C g.leadingCoeff = g := by sorry

-- @@Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map|tc-field-to-divisionring
example : ∀ {R : Type*} [inst : CommRing R] (K : Type*) [inst_1 : DivisionRing K] [inst_2 : Algebra R K] [IsFractionRing R K]
    [IsDomain R] [IsGCDMonoid R] {p q : Polynomial R},
    p.IsPrimitive → (p ∣ q ↔ Polynomial.map (algebraMap R K) p ∣ Polynomial.map (algebraMap R K) q) := by sorry

-- @@IsIntegrallyClosed.eq_map_mul_C_of_dvd|tc-commring-to-ring
example : ∀ {R : Type*} [inst : Ring R] (K : Type*) [inst_1 : Field K] [inst_2 : Algebra R K] [IsFractionRing R K]
    [IsIntegrallyClosed R] {f : Polynomial R},
    f.Monic →
      ∀ {g : Polynomial K},
        g ∣ Polynomial.map (algebraMap R K) f → ∃ g', Polynomial.map (algebraMap R K) g' * Polynomial.C g.leadingCoeff = g := by sorry

-- @@IsLocalization.integerNormalization.congr_simp|tc-commring-to-ring
example : ∀ {R : Type*} [inst : Ring R] (M M_1 : Submonoid R) (e_M : M = M_1) {S : Type*} [inst_1 : CommRing S]
    [inst_2 : Algebra R S] [inst_3 : IsLocalization M S] (p p_1 : Polynomial S),
    p = p_1 → IsLocalization.integerNormalization M p = IsLocalization.integerNormalization M_1 p_1 := by sorry

-- @@IsPrimitiveRoot.isRoot_cyclotomic|tc-commring-to-ring
example : ∀ {R : Type*} [inst : Ring R] {n : ℕ} [IsDomain R],
    0 < n → ∀ {μ : R}, IsPrimitiveRoot μ n → (Polynomial.cyclotomic n R).IsRoot μ := by sorry

-- @@IsPrimitiveRoot.minpoly_eq_cyclotomic_of_irreducible|tc-commring-to-ring
example : ∀ {K : Type*} [inst : Field K] {R : Type*} [inst_1 : Ring R] [IsDomain R] {μ : R} {n : ℕ}
    [inst_3 : Algebra K R],
    IsPrimitiveRoot μ n → Irreducible (Polynomial.cyclotomic n K) → ∀ [NeZero ↑n], Polynomial.cyclotomic n K = minpoly K μ := by sorry

-- @@IsPrimitiveRoot.isRoot_cyclotomic|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type*} [inst : CommRing R] {n : ℕ} [NoZeroDivisors R],
    0 < n → ∀ {μ : R}, IsPrimitiveRoot μ n → (Polynomial.cyclotomic n R).IsRoot μ := by sorry

-- @@IsPrimitiveRoot.minpoly_eq_cyclotomic_of_irreducible|tc-isdomain-to-nozerodivisors
example : ∀ {K : Type*} [inst : Field K] {R : Type*} [inst_1 : CommRing R] [NoZeroDivisors R] {μ : R} {n : ℕ}
    [inst_3 : Algebra K R],
    IsPrimitiveRoot μ n → Irreducible (Polynomial.cyclotomic n K) → ∀ [NeZero ↑n], Polynomial.cyclotomic n K = minpoly K μ := by sorry

-- @@IsPrimitiveRoot.minpoly_dvd_cyclotomic|tc-field-to-divisionring
example : ∀ {n : ℕ} {K : Type*} [inst : DivisionRing K] {μ : K},
    IsPrimitiveRoot μ n → 0 < n → ∀ [CharZero K], minpoly ℤ μ ∣ Polynomial.cyclotomic n ℤ := by sorry

-- @@IsPrimitiveRoot.minpoly_eq_cyclotomic_of_irreducible|tc-field-to-divisionring
example : ∀ {K : Type*} [inst : DivisionRing K] {R : Type*} [inst_1 : CommRing R] [IsDomain R] {μ : R} {n : ℕ}
    [inst_3 : Algebra K R],
    IsPrimitiveRoot μ n → Irreducible (Polynomial.cyclotomic n K) → ∀ [NeZero ↑n], Polynomial.cyclotomic n K = minpoly K μ := by sorry

-- @@IsPrimitiveRoot.pow_add_pow_eq_prod_add_mul|tc-commring-to-ring
example : ∀ {R : Type*} [inst : Ring R] {ζ : R} {n : ℕ} (x y : R) [inst_1 : IsDomain R],
    Odd n → IsPrimitiveRoot ζ n → x ^ n + y ^ n = ∏ ζ ∈ Polynomial.nthRootsFinset n 1, (x + ζ * y) := by sorry
