import Mathlib

-- CANDIDATE v2-0195|Subgroup.index_mul_card|tc-group-to-monoid
example : ∀ {G : Type u_1} [inst : Monoid G] (H : Subgroup G), H.index * Nat.card ↥H = Nat.card G := by sorry

-- CANDIDATE v2-0196|Polynomial.Chebyshev.natDegree_T|tc-isdomain-to-nozerodivisors
example : ∀ (R : Type u_1) [inst : CommRing R] [NoZeroDivisors R] [NeZero 2] (n : ℤ), (Polynomial.Chebyshev.T R n).natDegree = n.natAbs := by sorry

-- CANDIDATE v2-0197|IsIntegral.of_aeval_monic_of_isIntegral_coeff|tc-commring-to-ring
example : ∀ {R : Type u_4} {A : Type u_5} [inst : Ring R] [inst_1 : CommRing A] [inst_2 : Algebra R A] {x : A}
  {p : Polynomial A},
  p.Monic →
    p.natDegree ≠ 0 → IsIntegral R (Polynomial.eval x p) → (∀ (i : ℕ), IsIntegral R (p.coeff i)) → IsIntegral R x := by sorry

-- CANDIDATE v2-0198|IsGalois.fixedField_fixingSubgroup|tc-field-to-commring-domain
example : ∀ {F : Type u_1} [inst : CommRing F] {E : Type u_2} [inst_1 : Field E] [inst_2 : Algebra F E] (K : IntermediateField F E)
  [FiniteDimensional F E] [h : IsGalois F E], IntermediateField.fixedField K.fixingSubgroup = K := by sorry

-- CANDIDATE v2-0199|IsGalois.fixedField_fixingSubgroup|tc-field-to-divisionring
example : ∀ {F : Type u_1} [inst : DivisionRing F] {E : Type u_2} [inst_1 : Field E] [inst_2 : Algebra F E] (K : IntermediateField F E)
  [FiniteDimensional F E] [h : IsGalois F E], IntermediateField.fixedField K.fixingSubgroup = K := by sorry

-- CANDIDATE v2-0200|Ideal.iInf_span_singleton_natCast|tc-finite-drop
example : ∀ {R : Type u_2} [inst : CommRing R] {ι : Type u_3} {I : ι → ℕ}, (Pairwise fun i j => (I i).Coprime (I j)) → ⨅ i, Ideal.span {↑(I i)} = Ideal.span {↑(∏ i, I i)} := by sorry

-- CANDIDATE v2-0201|Polynomial.eq_of_natDegree_lt_card_of_eval_eq|tc-finite-drop-guarded
example : ∀ {R : Type u_1} [inst : CommRing R] [IsDomain R] (p q : Polynomial R) {ι : Type u_2} {f : ι → R}, Function.Injective f → (∀ (i : ι), Polynomial.eval (f i) p = Polynomial.eval (f i) q) → max p.natDegree q.natDegree < Fintype.card ι → p = q := by sorry

-- CANDIDATE v2-0202|Subgroup.isCyclic_of_le|tc-group-to-divisionmonoid
example : ∀ {G : Type u_2} [inst : DivisionMonoid G] {H H' : Subgroup G}, H ≤ H' → ∀ [IsCyclic ↥H'], IsCyclic ↥H := by sorry

-- CANDIDATE v2-0203|Subgroup.isCyclic_of_le|tc-group-to-monoid
example : ∀ {G : Type u_2} [inst : Monoid G] {H H' : Subgroup G}, H ≤ H' → ∀ [IsCyclic ↥H'], IsCyclic ↥H := by sorry

-- CANDIDATE v2-0204|Polynomial.Chebyshev.natDegree_U|tc-isdomain-to-nozerodivisors
example : ∀ (R : Type u_1) [inst : CommRing R] [NoZeroDivisors R] [NeZero 2] (n : ℤ),
  (Polynomial.Chebyshev.U R n).natDegree = (n + 1).natAbs - 1 := by sorry

-- CANDIDATE v2-0205|IsIntegrallyClosed.eq_map_mul_C_of_dvd|tc-commring-to-ring
example : ∀ {R : Type u_1} [inst : Ring R] (K : Type u_2) [inst_1 : Field K] [inst_2 : Algebra R K] [IsFractionRing R K]
  [IsIntegrallyClosed R] {f : Polynomial R},
  f.Monic →
    ∀ {g : Polynomial K},
      g ∣ Polynomial.map (algebraMap R K) f → ∃ g', Polynomial.map (algebraMap R K) g' * Polynomial.C g.leadingCoeff = g := by sorry

-- CANDIDATE v2-0206|IsGalois.tfae|tc-field-to-commring-domain
example : ∀ {F : Type u_1} [inst : CommRing F] {E : Type u_2} [inst_1 : Field E] [inst_2 : Algebra F E] [FiniteDimensional F E],
  [IsGalois F E, IntermediateField.fixedField ⊤ = ⊥, Nat.card Gal(E/F) = Module.finrank F E,
      ∃ p, p.Separable ∧ Polynomial.IsSplittingField F E p].TFAE := by sorry

-- CANDIDATE v2-0207|IsGalois.tfae|tc-field-to-divisionring
example : ∀ {F : Type u_1} [inst : DivisionRing F] {E : Type u_2} [inst_1 : Field E] [inst_2 : Algebra F E] [FiniteDimensional F E],
  [IsGalois F E, IntermediateField.fixedField ⊤ = ⊥, Nat.card Gal(E/F) = Module.finrank F E,
      ∃ p, p.Separable ∧ Polynomial.IsSplittingField F E p].TFAE := by sorry

-- CANDIDATE v2-0208|Ideal.mem_span_range_iff_exists_fun|tc-finite-drop
example : ∀ {α : Type u_1} {R : Type u_2} [inst : Semiring R] {x : R} {v : α → R}, x ∈ Ideal.span (Set.range v) ↔ ∃ c, ∑ i, c i * v i = x := by sorry

-- CANDIDATE v2-0209|Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero|tc-finite-drop-guarded
example : ∀ {R : Type u_1} [inst : CommRing R] [IsDomain R] (p : Polynomial R) {ι : Type u_2} {f : ι → R}, Function.Injective f → (∀ (i : ι), Polynomial.eval (f i) p = 0) → p.natDegree < Fintype.card ι → p = 0 := by sorry
