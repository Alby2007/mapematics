import Mathlib

-- CANDIDATE v2-0210|Subgroup.mem_zpowers_iff|tc-group-to-divisionmonoid
example : ∀ {G : Type u_1} [inst : DivisionMonoid G] {g h : G}, h ∈ Subgroup.zpowers g ↔ ∃ k, g ^ k = h := by sorry

-- CANDIDATE v2-0211|Subgroup.mem_zpowers_iff|tc-group-to-monoid
example : ∀ {G : Type u_1} [inst : Monoid G] {g h : G}, h ∈ Subgroup.zpowers g ↔ ∃ k, g ^ k = h := by sorry

-- CANDIDATE v2-0212|Polynomial.Chebyshev.natDegree_U_natCast|tc-isdomain-to-nozerodivisors
example : ∀ (R : Type u_1) [inst : CommRing R] [NoZeroDivisors R] [NeZero 2] (n : ℕ), (Polynomial.Chebyshev.U R ↑n).natDegree = n := by sorry

-- CANDIDATE v2-0213|IsPrimitiveRoot.minpoly_eq_cyclotomic_of_irreducible|tc-commring-to-ring
example : ∀ {K : Type u_2} [inst : Field K] {R : Type u_3} [inst_1 : Ring R] [IsDomain R] {μ : R} {n : ℕ}
  [inst_3 : Algebra K R],
  IsPrimitiveRoot μ n → Irreducible (Polynomial.cyclotomic n K) → ∀ [NeZero ↑n], Polynomial.cyclotomic n K = minpoly K μ := by sorry

-- CANDIDATE v2-0214|gal_X_pow_sub_C_isSolvable|tc-field-to-commring-domain
example : ∀ {F : Type u_1} [inst : CommRing F] (n : ℕ) (x : F), Group.IsSolvable (Polynomial.X ^ n - Polynomial.C x).Gal := by sorry

-- CANDIDATE v2-0215|gal_X_pow_sub_C_isSolvable|tc-field-to-divisionring
example : ∀ {F : Type u_1} [inst : DivisionRing F] (n : ℕ) (x : F), Group.IsSolvable (Polynomial.X ^ n - Polynomial.C x).Gal := by sorry

-- CANDIDATE v2-0216|Ideal.quotientInfRingEquivPiQuotient_mk_apply|tc-finite-drop
example : ∀ {R : Type u_2} [inst : CommRing R] {ι : Type u_3} {f : ι → Ideal R} (hf : Pairwise (Function.onFun IsCoprime f)) (x : R) (i : ι), (Ideal.quotientInfRingEquivPiQuotient f hf) ((Ideal.Quotient.mk (⨅ i, f i)) x) i = (Ideal.Quotient.mk (f i)) x := by sorry

-- CANDIDATE v2-0217|Polynomial.irreducible_of_dvd_cyclotomic_of_natDegree|tc-finite-drop-guarded
example : ∀ {K : Type u_1} [inst : Field K] {p f n : ℕ} {P : Polynomial K}, Fintype.card K = p ^ f → ∀ (hn : p.Coprime n) [hp : Fact (Nat.Prime p)], P ∣ Polynomial.cyclotomic n K → P.natDegree = orderOf (ZMod.unitOfCoprime (p ^ f) ⋯) → Irreducible P := by sorry

-- CANDIDATE v2-0218|Subgroup.relIndex_mul_card|tc-group-to-divisionmonoid
example : ∀ {G : Type u_1} [inst : DivisionMonoid G] (H K : Subgroup G), H.relIndex K * Nat.card ↥(H ⊓ K) = Nat.card ↥K := by sorry

-- CANDIDATE v2-0219|Subgroup.relIndex_mul_card|tc-group-to-monoid
example : ∀ {G : Type u_1} [inst : Monoid G] (H K : Subgroup G), H.relIndex K * Nat.card ↥(H ⊓ K) = Nat.card ↥K := by sorry

-- CANDIDATE v2-0220|Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u_1} [inst : CommRing R] (K : Type u_2) [inst_1 : Field K] [inst_2 : Algebra R K] [IsFractionRing R K]
  [NoZeroDivisors R] [IsGCDMonoid R] {p q : Polynomial R},
  p.IsPrimitive → (p ∣ q ↔ Polynomial.map (algebraMap R K) p ∣ Polynomial.map (algebraMap R K) q) := by sorry

-- CANDIDATE v2-0221|Multiset.prod_X_sub_C_dvd_iff_le_roots|tc-commring-to-ring
example : ∀ {R : Type u} [inst : Ring R] [inst_1 : IsDomain R] {p : Polynomial R},
  p ≠ 0 → ∀ (s : Multiset R), (Multiset.map (fun a => Polynomial.X - Polynomial.C a) s).prod ∣ p ↔ s ≤ p.roots := by sorry

-- CANDIDATE v2-0222|isSolvable_gal_minpoly|tc-field-to-commring-domain
example : ∀ {F : Type u_1} {E : Type u_2} [inst : CommRing F] [inst_1 : Field E] [inst_2 : Algebra F E] {x : E},
  x ∈ solvableByRad F E → Group.IsSolvable (minpoly F x).Gal := by sorry

-- CANDIDATE v2-0223|isSolvable_gal_minpoly|tc-field-to-divisionring
example : ∀ {F : Type u_1} {E : Type u_2} [inst : DivisionRing F] [inst_1 : Field E] [inst_2 : Algebra F E] {x : E},
  x ∈ solvableByRad F E → Group.IsSolvable (minpoly F x).Gal := by sorry

-- CANDIDATE v2-0224|Ideal.quotientInfRingEquivPiQuotient_mk_eq|tc-finite-drop
example : ∀ {R : Type u_2} [inst : CommRing R] {ι : Type u_3} {f : ι → Ideal R} (hf : Pairwise (Function.onFun IsCoprime f)) (x : R), (Ideal.quotientInfRingEquivPiQuotient f hf) ((Ideal.Quotient.mk (⨅ i, f i)) x) = fun x_1 => (Ideal.Quotient.mk (f x_1)) x := by sorry
