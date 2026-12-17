import Mathlib

-- CANDIDATE v2-0054|Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u_1} [inst : CommRing R] {K : Type u_2} [inst_1 : Field K] [inst_2 : Algebra R K] [IsFractionRing R K]
  [NoZeroDivisors R] [IsGCDMonoid R] {p : Polynomial R},
  p.IsPrimitive → (Irreducible p ↔ Irreducible (Polynomial.map (algebraMap R K) p)) := by
  exact?

-- CANDIDATE v2-0076|Polynomial.irreducible_of_eisenstein_criterion|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u_1} [inst : CommRing R] [NoZeroDivisors R] {f : Polynomial R} {P : Ideal R},
  P.IsPrime →
    f.leadingCoeff ∉ P →
      (∀ (n : ℕ), ↑n < f.degree → f.coeff n ∈ P) → 0 < f.degree → f.coeff 0 ∉ P ^ 2 → f.IsPrimitive → Irreducible f := by
  exact?

-- CANDIDATE v2-0007|IsPGroup.exists_card_eq|tc-finite-drop-guarded
example : ∀ {p : ℕ} {G : Type u_1} [inst : Group G] [Fact (Nat.Prime p)] , IsPGroup p G → ∃ n, Nat.card G = p ^ n := by
  exact?

-- CANDIDATE v2-0345|Polynomial.Monic.dvd_iff_fraction_map_dvd_fraction_map|tc-field-to-commring-domain
example : ∀ {R : Type u_1} [inst : CommRing R] {K : Type u_2} [inst_1 : CommRing K] [inst_2 : Algebra R K] [IsFractionRing R K]
  [IsIntegrallyClosed R] {p q : Polynomial R},
  p.Monic → q.Monic → (Polynomial.map (algebraMap R K) q ∣ Polynomial.map (algebraMap R K) p ↔ q ∣ p) := by
  exact?

-- CANDIDATE v2-0092|FiniteField.nonempty_algHom_iff_finrank_dvd|tc-field-to-commring-domain
example : ∀ {F : Type u_3} {K : Type u_4} {L : Type u_5} [inst : CommRing F] [inst_1 : Field K] [inst_2 : Algebra F K]
  [inst_3 : Field L] [inst_4 : Algebra F L] [Finite L], Nonempty (K →ₐ[F] L) ↔ Module.finrank F K ∣ Module.finrank F L := by
  exact?

-- CANDIDATE v2-0107|IsPGroup.isMulCommutative_of_card_eq_prime_sq|tc-group-to-divisionmonoid
example : ∀ {p : ℕ} {G : Type u_1} [inst : DivisionMonoid G] [Fact (Nat.Prime p)], Nat.card G = p ^ 2 → IsMulCommutative G := by
  exact?

-- CANDIDATE v2-0059|Field.exists_primitive_element_of_finite_bot|tc-field-to-commring-domain
example : ∀ (F : Type u_1) [inst : CommRing F] (E : Type u_2) [inst_1 : Field E] [inst_2 : Algebra F E] [Finite F]
  [FiniteDimensional F E], ∃ α, F⟮α⟯ = ⊤ := by
  exact?

-- CANDIDATE v2-0014|Polynomial.IsEisensteinAt.irreducible|tc-commring-to-ring
example : ∀ {R : Type u} [inst : Ring R] [IsDomain R] {𝓟 : Ideal R} {f : Polynomial R},
  f.IsEisensteinAt 𝓟 → 𝓟.IsPrime → f.IsPrimitive → 0 < f.natDegree → Irreducible f := by
  exact?

-- CANDIDATE v2-0000|Ideal.Quotient.maximal_ideal_iff_isField_quotient|rw-ideal-twosided
example : ∀ {R : Type u_4} [inst : Ring R] (I : Ideal R) [I.IsTwoSided], I.IsMaximal ↔ IsField (R ⧸ I) := by
  exact?

-- CANDIDATE v2-0151|MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group|tc-group-to-monoid
example : ∀ (G : Type u) (X : Type v) [inst : Monoid G] [inst_1 : MulAction G X] [inst_2 : Fintype G]
  [inst_3 : (g : G) → Fintype ↑(MulAction.fixedBy X g)] [inst_4 : Fintype (Quotient (MulAction.orbitRel G X))],
  ∑ g, Fintype.card ↑(MulAction.fixedBy X g) = Fintype.card (Quotient (MulAction.orbitRel G X)) * Fintype.card G := by
  exact?
