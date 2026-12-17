import Mathlib

-- CANDIDATE v2-0015|Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map|tc-field-to-commring-domain
example : ∀ {R : Type u_1} [inst : CommRing R] {K : Type u_2} [inst_1 : CommRing K] [inst_2 : Algebra R K] [IsFractionRing R K]
  [IsDomain R] [IsGCDMonoid R] {p : Polynomial R},
  p.IsPrimitive → (Irreducible p ↔ Irreducible (Polynomial.map (algebraMap R K) p)) := by sorry

-- CANDIDATE v2-0016|Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map|tc-field-to-divisionring
example : ∀ {R : Type u_1} [inst : CommRing R] {K : Type u_2} [inst_1 : DivisionRing K] [inst_2 : Algebra R K] [IsFractionRing R K]
  [IsDomain R] [IsGCDMonoid R] {p : Polynomial R},
  p.IsPrimitive → (Irreducible p ↔ Irreducible (Polynomial.map (algebraMap R K) p)) := by sorry

-- CANDIDATE v2-0017|Equiv.Perm.IsCycle.isConj_iff|tc-finite-drop
example : ∀ {α : Type u_2} [inst_1 : DecidableEq α] {σ τ : Equiv.Perm α}, σ.IsCycle → τ.IsCycle → (IsConj σ τ ↔ σ.support.card = τ.support.card) := by sorry

-- CANDIDATE v2-0018|IsPGroup.iff_card|tc-finite-drop-guarded
example : ∀ {p : ℕ} {G : Type u_1} [inst : Group G] [Fact (Nat.Prime p)] , IsPGroup p G ↔ ∃ n, Nat.card G = p ^ n := by sorry

-- CANDIDATE v2-0019|AddCommGroup.equiv_free_prod_directSum_zmod|tc-group-to-divisionmonoid
example : ∀ (G : Type u) [inst : AddCommDivisionMonoid G] [hG : AddGroup.FG G],
  ∃ n ι x p,
    ∃ (_ : ∀ (i : ι), Nat.Prime (p i)), ∃ e, Nonempty (G ≃+ (Fin n →₀ ℤ) × DirectSum ι fun i => ZMod (p i ^ e i)) := by sorry

-- CANDIDATE v2-0020|AddCommGroup.equiv_free_prod_directSum_zmod|tc-group-to-monoid
example : ∀ (G : Type u) [inst : AddCommMonoid G] [hG : AddGroup.FG G],
  ∃ n ι x p,
    ∃ (_ : ∀ (i : ι), Nat.Prime (p i)), ∃ e, Nonempty (G ≃+ (Fin n →₀ ℤ) × DirectSum ι fun i => ZMod (p i ^ e i)) := by sorry

-- CANDIDATE v2-0021|Ideal.irreducible_iff_isMaximal_span_singleton|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u} [inst : CommSemiring R] [IsPrincipalIdealRing R] [NoZeroDivisors R] {p : R},
  p ≠ 0 → (Irreducible p ↔ Ideal.IsMaximal (R ∙ p)) := by sorry

-- CANDIDATE v2-0022|MvPolynomial.eval₂_C_mk_eq_zero|rw-ideal-twosided
example : ∀ {R : Type u_1} {σ : Type u_2} [inst : Ring R] {I : Ideal R} [I.IsTwoSided] {a : MvPolynomial σ R},
  a ∈ Ideal.map MvPolynomial.C I →
    (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Ideal.Quotient.mk I)) MvPolynomial.X) a = 0 := by sorry

-- CANDIDATE v2-0023|Polynomial.card_roots'|rw-roots-to-evalset
example : ∀ {R : Type u} [inst : Ring R] (p : Polynomial R), (Set.ncard {x | Polynomial.eval x p = 0}) ≤ p.natDegree := by sorry

-- CANDIDATE v2-0024|CommGroup.equiv_free_prod_prod_multiplicative_zmod|tc-commgroup-to-group
example : ∀ (G : Type u_1) [inst : Group G] [hG : Group.FG G],
  ∃ ι j x x p,
    ∃ (_ : ∀ (i : ι), Nat.Prime (p i)),
      ∃ e, Nonempty (G ≃* (j → Multiplicative ℤ) × ((i : ι) → Multiplicative (ZMod (p i ^ e i)))) := by sorry

-- CANDIDATE v2-0025|Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map|tc-commring-to-ring
example : ∀ {R : Type u_1} [inst : Ring R] {K : Type u_2} [inst_1 : Field K] [inst_2 : Algebra R K] [IsFractionRing R K]
  [IsDomain R] [IsGCDMonoid R] {p : Polynomial R},
  p.IsPrimitive → (Irreducible p ↔ Irreducible (Polynomial.map (algebraMap R K) p)) := by sorry

-- CANDIDATE v2-0026|den_dvd_of_is_root|tc-field-to-commring-domain
example : ∀ {A : Type u_1} {K : Type u_2} [inst : CommRing A] [inst_1 : IsDomain A] [inst_2 : UniqueFactorizationMonoid A]
  [inst_3 : CommRing K] [inst_4 : Algebra A K] [inst_5 : IsFractionRing A K] {p : Polynomial A} {r : K},
  (Polynomial.aeval r) p = 0 → ↑(IsFractionRing.den A r) ∣ p.leadingCoeff := by sorry

-- CANDIDATE v2-0027|den_dvd_of_is_root|tc-field-to-divisionring
example : ∀ {A : Type u_1} {K : Type u_2} [inst : CommRing A] [inst_1 : IsDomain A] [inst_2 : UniqueFactorizationMonoid A]
  [inst_3 : DivisionRing K] [inst_4 : Algebra A K] [inst_5 : IsFractionRing A K] {p : Polynomial A} {r : K},
  (Polynomial.aeval r) p = 0 → ↑(IsFractionRing.den A r) ∣ p.leadingCoeff := by sorry

-- CANDIDATE v2-0028|Equiv.Perm.closure_three_cycles_eq_alternating|tc-finite-drop
example : ∀ {α : Type u_1} [inst_1 : DecidableEq α], Subgroup.closure {σ | σ.IsThreeCycle} = alternatingGroup α := by sorry

-- CANDIDATE v2-0029|MulAction.card_orbit_mul_card_stabilizer_eq_card_group|tc-finite-drop-guarded
example : ∀ (G : Type u) {X : Type v} [inst : Group G] [inst_1 : MulAction G X] (b : X) [inst_3 : Fintype ↑(MulAction.orbit G b)] [inst_4 : Fintype ↥(MulAction.stabilizer G b)], Fintype.card ↑(MulAction.orbit G b) * Fintype.card ↥(MulAction.stabilizer G b) = Fintype.card G := by sorry
