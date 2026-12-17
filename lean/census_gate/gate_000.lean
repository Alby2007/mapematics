import Mathlib

-- @@v2-0000|Ideal.Quotient.maximal_ideal_iff_isField_quotient|rw-ideal-twosided
example : ∀ {R : Type u_4} [inst : Ring R] (I : Ideal R) [I.IsTwoSided], I.IsMaximal ↔ IsField (R ⧸ I) := by sorry

-- @@v2-0001|Polynomial.card_roots|rw-roots-to-evalset
example : ∀ {R : Type u} [inst : Ring R] {p : Polynomial R}, p ≠ 0 → ↑(Set.encard {x | Polynomial.eval x p = 0}) ≤ p.degree := by sorry

-- @@v2-0002|AddCommGroup.equiv_directSum_zmod_of_finite|tc-commgroup-to-group
example : ∀ (G : Type u) [inst : AddGroup G] [Finite G],
  ∃ ι x p, ∃ (_ : ∀ (i : ι), Nat.Prime (p i)), ∃ e, Nonempty (G ≃+ DirectSum ι fun i => ZMod (p i ^ e i)) := by sorry

-- @@v2-0007|IsPGroup.exists_card_eq|tc-finite-drop-guarded
example : ∀ {p : ℕ} {G : Type u_1} [inst : Group G] [Fact (Nat.Prime p)] , IsPGroup p G → ∃ n, Nat.card G = p ^ n := by sorry

-- @@v2-0009|AddCommGroup.equiv_directSum_zmod_of_finite|tc-group-to-monoid
example : ∀ (G : Type u) [inst : AddCommMonoid G] [Finite G],
  ∃ ι x p, ∃ (_ : ∀ (i : ι), Nat.Prime (p i)), ∃ e, Nonempty (G ≃+ DirectSum ι fun i => ZMod (p i ^ e i)) := by sorry

-- @@v2-0010|Ideal.Quotient.isDomain_iff_prime|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u_3} [inst : Ring R] (I : Ideal R) [inst_1 : I.IsTwoSided], NoZeroDivisors (R ⧸ I) ↔ I.IsPrime := by sorry

-- @@v2-0011|Ideal.eval₂_C_mk_eq_zero|rw-ideal-twosided
example : ∀ {R : Type u_1} [inst : Ring R] {I : Ideal R} [I.IsTwoSided],
  ∀ f ∈ Ideal.map Polynomial.C I, (Polynomial.eval₂RingHom (Polynomial.C.comp (Ideal.Quotient.mk I)) Polynomial.X) f = 0 := by sorry

-- @@v2-0012|Polynomial.Monic.roots_map_of_card_eq_natDegree|rw-roots-to-evalset
example : ∀ {A : Type u_1} {B : Type u_2} [inst : Ring A] [inst_1 : CommRing B] [inst_3 : IsDomain B]
 {p : Polynomial A},
 p.Monic → ∀ (f : A →+* B), (Set.encard {x | Polynomial.eval x p = 0}) = p.natDegree → Multiset.map (⇑f) p.roots = (Polynomial.map f p).roots := by sorry

-- @@v2-0013|AddCommGroup.equiv_free_prod_directSum_zmod|tc-commgroup-to-group
example : ∀ (G : Type u) [inst : AddGroup G] [hG : AddGroup.FG G],
  ∃ n ι x p,
    ∃ (_ : ∀ (i : ι), Nat.Prime (p i)), ∃ e, Nonempty (G ≃+ (Fin n →₀ ℤ) × DirectSum ι fun i => ZMod (p i ^ e i)) := by sorry

-- @@v2-0014|Polynomial.IsEisensteinAt.irreducible|tc-commring-to-ring
example : ∀ {R : Type u} [inst : Ring R] [IsDomain R] {𝓟 : Ideal R} {f : Polynomial R},
  f.IsEisensteinAt 𝓟 → 𝓟.IsPrime → f.IsPrimitive → 0 < f.natDegree → Irreducible f := by sorry

-- @@v2-0015|Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map|tc-field-to-commring-domain
example : ∀ {R : Type u_1} [inst : CommRing R] {K : Type u_2} [inst_1 : CommRing K] [IsDomain K] [inst_2 : Algebra R K] [IsFractionRing R K]
  [IsDomain R] [IsGCDMonoid R] {p : Polynomial R},
  p.IsPrimitive → (Irreducible p ↔ Irreducible (Polynomial.map (algebraMap R K) p)) := by sorry

-- @@v2-0018|IsPGroup.iff_card|tc-finite-drop-guarded
example : ∀ {p : ℕ} {G : Type u_1} [inst : Group G] [Fact (Nat.Prime p)] , IsPGroup p G ↔ ∃ n, Nat.card G = p ^ n := by sorry

-- @@v2-0021|Ideal.irreducible_iff_isMaximal_span_singleton|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u} [inst : CommSemiring R] [IsPrincipalIdealRing R] [NoZeroDivisors R] {p : R},
  p ≠ 0 → (Irreducible p ↔ Ideal.IsMaximal (R ∙ p)) := by sorry

-- @@v2-0023|Polynomial.card_roots'|rw-roots-to-evalset
example : ∀ {R : Type u} [inst : Ring R] (p : Polynomial R), (Set.encard {x | Polynomial.eval x p = 0}) ≤ p.natDegree := by sorry

-- @@v2-0024|CommGroup.equiv_free_prod_prod_multiplicative_zmod|tc-commgroup-to-group
example : ∀ (G : Type u_1) [inst : Group G] [hG : Group.FG G],
  ∃ ι j x x p,
    ∃ (_ : ∀ (i : ι), Nat.Prime (p i)),
      ∃ e, Nonempty (G ≃* (j → Multiplicative ℤ) × ((i : ι) → Multiplicative (ZMod (p i ^ e i)))) := by sorry
