import Mathlib

-- CANDIDATE v2-0000|Ideal.Quotient.maximal_ideal_iff_isField_quotient|rw-ideal-twosided
example : ∀ {R : Type u_4} [inst : Ring R] (I : Ideal R) [I.IsTwoSided], I.IsMaximal ↔ IsField (R ⧸ I) := by sorry

-- CANDIDATE v2-0001|Polynomial.card_roots|rw-roots-to-evalset
example : ∀ {R : Type u} [inst : Ring R] {p : Polynomial R}, p ≠ 0 → ↑(Set.ncard {x | Polynomial.eval x p = 0}) ≤ p.degree := by sorry

-- CANDIDATE v2-0002|AddCommGroup.equiv_directSum_zmod_of_finite|tc-commgroup-to-group
example : ∀ (G : Type u) [inst : AddGroup G] [Finite G],
  ∃ ι x p, ∃ (_ : ∀ (i : ι), Nat.Prime (p i)), ∃ e, Nonempty (G ≃+ DirectSum ι fun i => ZMod (p i ^ e i)) := by sorry

-- CANDIDATE v2-0003|Ideal.Quotient.maximal_ideal_iff_isField_quotient|tc-commring-to-ring
example : ∀ {R : Type u_4} [inst : Ring R] (I : Ideal R), I.IsMaximal ↔ IsField (R ⧸ I) := by sorry

-- CANDIDATE v2-0004|Ideal.Quotient.maximal_ideal_iff_isField_quotient|tc-field-to-commring-domain
example : ∀ {R : Type u_4} [inst : CommRing R] (I : Ideal R), I.IsMaximal ↔ IsCommRing (R ⧸ I) := by sorry

-- CANDIDATE v2-0005|Ideal.Quotient.maximal_ideal_iff_isField_quotient|tc-field-to-divisionring
example : ∀ {R : Type u_4} [inst : CommRing R] (I : Ideal R), I.IsMaximal ↔ IsDivisionRing (R ⧸ I) := by sorry

-- CANDIDATE v2-0006|AddCommGroup.equiv_directSum_zmod_of_finite|tc-finite-drop
example : ∀ (G : Type u) [inst : AddCommGroup G] , ∃ ι x p, ∃ (_ : ∀ (i : ι), Nat.Prime (p i)), ∃ e, Nonempty (G ≃+ DirectSum ι fun i => ZMod (p i ^ e i)) := by sorry

-- CANDIDATE v2-0007|IsPGroup.exists_card_eq|tc-finite-drop-guarded
example : ∀ {p : ℕ} {G : Type u_1} [inst : Group G] [Fact (Nat.Prime p)] , IsPGroup p G → ∃ n, Nat.card G = p ^ n := by sorry

-- CANDIDATE v2-0008|AddCommGroup.equiv_directSum_zmod_of_finite|tc-group-to-divisionmonoid
example : ∀ (G : Type u) [inst : AddCommDivisionMonoid G] [Finite G],
  ∃ ι x p, ∃ (_ : ∀ (i : ι), Nat.Prime (p i)), ∃ e, Nonempty (G ≃+ DirectSum ι fun i => ZMod (p i ^ e i)) := by sorry

-- CANDIDATE v2-0009|AddCommGroup.equiv_directSum_zmod_of_finite|tc-group-to-monoid
example : ∀ (G : Type u) [inst : AddCommMonoid G] [Finite G],
  ∃ ι x p, ∃ (_ : ∀ (i : ι), Nat.Prime (p i)), ∃ e, Nonempty (G ≃+ DirectSum ι fun i => ZMod (p i ^ e i)) := by sorry

-- CANDIDATE v2-0010|Ideal.Quotient.isDomain_iff_prime|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u_3} [inst : Ring R] (I : Ideal R) [inst_1 : I.IsTwoSided], NoZeroDivisors (R ⧸ I) ↔ I.IsPrime := by sorry

-- CANDIDATE v2-0011|Ideal.eval₂_C_mk_eq_zero|rw-ideal-twosided
example : ∀ {R : Type u_1} [inst : Ring R] {I : Ideal R} [I.IsTwoSided],
  ∀ f ∈ Ideal.map Polynomial.C I, (Polynomial.eval₂RingHom (Polynomial.C.comp (Ideal.Quotient.mk I)) Polynomial.X) f = 0 := by sorry

-- CANDIDATE v2-0012|Polynomial.Monic.roots_map_of_card_eq_natDegree|rw-roots-to-evalset
example : ∀ {A : Type u_1} {B : Type u_2} [inst : Ring A] [inst_1 : CommRing B] [inst_3 : IsDomain B]
 {p : Polynomial A},
 p.Monic → ∀ (f : A →+* B), (Set.ncard {x | Polynomial.eval x p = 0}) = p.natDegree → Multiset.map (⇑f) p.roots = (Polynomial.map f p).roots := by sorry

-- CANDIDATE v2-0013|AddCommGroup.equiv_free_prod_directSum_zmod|tc-commgroup-to-group
example : ∀ (G : Type u) [inst : AddGroup G] [hG : AddGroup.FG G],
  ∃ n ι x p,
    ∃ (_ : ∀ (i : ι), Nat.Prime (p i)), ∃ e, Nonempty (G ≃+ (Fin n →₀ ℤ) × DirectSum ι fun i => ZMod (p i ^ e i)) := by sorry

-- CANDIDATE v2-0014|Polynomial.IsEisensteinAt.irreducible|tc-commring-to-ring
example : ∀ {R : Type u} [inst : Ring R] [IsDomain R] {𝓟 : Ideal R} {f : Polynomial R},
  f.IsEisensteinAt 𝓟 → 𝓟.IsPrime → f.IsPrimitive → 0 < f.natDegree → Irreducible f := by sorry
