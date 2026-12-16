import Mathlib

-- @@IsPrimitiveRoot.pow_sub_pow_eq_prod_sub_mul|tc-commring-to-ring
example : ∀ {R : Type*} [inst : Ring R] {ζ : R} {n : ℕ} (x y : R) [inst_1 : IsDomain R],
    0 < n → IsPrimitiveRoot ζ n → x ^ n - y ^ n = ∏ ζ ∈ Polynomial.nthRootsFinset n 1, (x - ζ * y) := by sorry

-- @@IsPrimitiveRoot.pow_add_pow_eq_prod_add_mul|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type*} [inst : CommRing R] {ζ : R} {n : ℕ} (x y : R) [inst_1 : NoZeroDivisors R],
    Odd n → IsPrimitiveRoot ζ n → x ^ n + y ^ n = ∏ ζ ∈ Polynomial.nthRootsFinset n 1, (x + ζ * y) := by sorry

-- @@IsPrimitiveRoot.pow_sub_pow_eq_prod_sub_mul|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type*} [inst : CommRing R] {ζ : R} {n : ℕ} (x y : R) [inst_1 : NoZeroDivisors R],
    0 < n → IsPrimitiveRoot ζ n → x ^ n - y ^ n = ∏ ζ ∈ Polynomial.nthRootsFinset n 1, (x - ζ * y) := by sorry

-- @@Polynomial.C_content_dvd|tc-commring-to-ring
example : ∀ {R : Type*} [inst : Ring R] [inst_1 : NormalizedGCDMonoid R] (p : Polynomial R), Polynomial.C p.content ∣ p := by sorry

-- @@Polynomial.IsPrimitive.content_eq_one|tc-commring-to-ring
example : ∀ {R : Type*} [inst : Ring R] [inst_1 : NormalizedGCDMonoid R] {p : Polynomial R}, p.IsPrimitive → p.content = 1 := by sorry

-- @@Polynomial.C_div|tc-field-to-divisionring
example : ∀ {R : Type*} {a b : R} [inst : DivisionRing R], Polynomial.C (a / b) = Polynomial.C a / Polynomial.C b := by sorry

-- @@Polynomial.C_mul_dvd|tc-field-to-divisionring
example : ∀ {R : Type*} {a : R} [inst : DivisionRing R] {p q : Polynomial R}, a ≠ 0 → (Polynomial.C a * p ∣ q ↔ p ∣ q) := by sorry

-- @@Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type*} [inst : CommRing R] (K : Type*) [inst_1 : Field K] [inst_2 : Algebra R K] [IsFractionRing R K]
    [NoZeroDivisors R] [IsGCDMonoid R] {p q : Polynomial R},
    p.IsPrimitive → (p ∣ q ↔ Polynomial.map (algebraMap R K) p ∣ Polynomial.map (algebraMap R K) q) := by sorry

-- @@Polynomial.IsPrimitive.dvd_of_fraction_map_dvd_fraction_map|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type*} [inst : CommRing R] {K : Type*} [inst_1 : Field K] [inst_2 : Algebra R K] [IsFractionRing R K]
    [NoZeroDivisors R] [IsGCDMonoid R] {p q : Polynomial R},
    p.IsPrimitive → Polynomial.map (algebraMap R K) p ∣ Polynomial.map (algebraMap R K) q → p ∣ q := by sorry

-- @@Polynomial.IsWeaklyEisensteinAt.exists_mem_adjoin_mul_eq_pow_natDegree_le|tc-commring-to-ring
example : ∀ {R : Type*} [inst : Ring R] {f : Polynomial R} {S : Type v} [inst_1 : CommRing S] [inst_2 : Algebra R S] {p : R}
    {x : S},
    (Polynomial.aeval x) f = 0 →
      f.Monic →
        f.IsWeaklyEisensteinAt (R ∙ p) →
          ∀ (i : ℕ), (Polynomial.map (algebraMap R S) f).natDegree ≤ i → ∃ y ∈ R[x], (algebraMap R S) p * y = x ^ i := by sorry

-- @@Polynomial.IsWeaklyEisensteinAt.exists_mem_adjoin_mul_eq_pow_natDegree|tc-commring-to-ring
example : ∀ {R : Type*} [inst : Ring R] {f : Polynomial R} {S : Type v} [inst_1 : CommRing S] [inst_2 : Algebra R S] {p : R}
    {x : S},
    (Polynomial.aeval x) f = 0 →
      f.Monic →
        f.IsWeaklyEisensteinAt (R ∙ p) →
          ∃ y ∈ R[x], (algebraMap R S) p * y = x ^ (Polynomial.map (algebraMap R S) f).natDegree := by sorry

-- @@Polynomial.Monic.normalize_eq_self|tc-commring-to-ring
example : ∀ {R : Type*} [inst : Ring R] [inst_1 : NoZeroDivisors R] [inst_2 : NormalizationMonoid R] {p : Polynomial R},
    p.Monic → normalize p = p := by sorry

-- @@Polynomial.X_eq_normalize|tc-commring-to-ring
example : ∀ {R : Type*} [inst : Ring R] [inst_1 : NoZeroDivisors R] [inst_2 : NormalizationMonoid R],
    Polynomial.X = normalize Polynomial.X := by sorry

-- @@Polynomial.X_pow_sub_one_splits|tc-field-to-divisionring
example : ∀ {K : Type*} [inst : DivisionRing K] {ζ : K} {n : ℕ}, IsPrimitiveRoot ζ n → (Polynomial.X ^ n - Polynomial.C 1).Splits := by sorry

-- @@Polynomial.cyclotomic'_splits|tc-field-to-divisionring
example : ∀ {K : Type*} [inst : DivisionRing K] (n : ℕ), (Polynomial.cyclotomic' n K).Splits := by sorry
