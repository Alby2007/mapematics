import Mathlib

-- @@v2-0091|Polynomial.modByMonic_X_sub_C_eq_C_eval|tc-commring-to-ring
example : ∀ {R : Type u} [inst : Ring R] (p : Polynomial R) (a : R),
  p %ₘ (Polynomial.X - Polynomial.C a) = Polynomial.C (Polynomial.eval a p) := by sorry

-- @@v2-0092|FiniteField.nonempty_algHom_iff_finrank_dvd|tc-field-to-commring-domain
example : ∀ {F : Type u_3} {K : Type u_4} {L : Type u_5} [inst : CommRing F] [IsDomain F] [inst_1 : Field K] [inst_2 : Algebra F K]
  [inst_3 : Field L] [inst_4 : Algebra F L] [Finite L], Nonempty (K →ₐ[F] L) ↔ Module.finrank F K ∣ Module.finrank F L := by sorry

-- @@v2-0098|num_dvd_of_is_root|tc-isdomain-to-nozerodivisors
example : ∀ {A : Type u_1} {K : Type u_2} [inst : CommRing A] [inst_1 : NoZeroDivisors A] [inst_2 : UniqueFactorizationMonoid A]
  [inst_3 : Field K] [inst_4 : Algebra A K] [inst_5 : IsFractionRing A K] {p : Polynomial A} {r : K},
  (Polynomial.aeval r) p = 0 → IsFractionRing.num A r ∣ p.coeff 0 := by sorry

-- @@v2-0099|Ideal.Quotient.isUnit_mk_pow_iff_notMem|rw-ideal-twosided
example : ∀ {S : Type u_1} [inst : Ring S] (I : Ideal S) [I.IsTwoSided] [I.IsMaximal] {n : ℕ},
  n ≠ 0 → ∀ {x : S}, IsUnit ((Ideal.Quotient.mk (I ^ n)) x) ↔ x ∉ I := by sorry

-- @@v2-0100|Polynomial.card_roots_sub_C|rw-roots-to-evalset
example : ∀ {R : Type u} [inst : Ring R] {p : Polynomial R} {a : R},
 0 < p.degree → ↑(p - Polynomial.C a).roots.card ≤ p.degree := by sorry

-- @@v2-0103|FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic|tc-field-to-commring-domain
example : ∀ (K : Type u_1) [inst : CommRing K] [IsDomain K] [inst_1 : Fintype K] (L : Type u_3) [inst_2 : Field L] [inst_3 : Algebra K L]
  [inst_4 : Finite L], orderOf (FiniteField.frobeniusAlgEquivOfAlgebraic K L) = Module.finrank K L := by sorry

-- @@v2-0104|FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic|tc-field-to-divisionring
example : ∀ (K : Type u_1) [inst : DivisionRing K] [inst_1 : Fintype K] (L : Type u_3) [inst_2 : Field L] [inst_3 : Algebra K L]
  [inst_4 : Finite L], orderOf (FiniteField.frobeniusAlgEquivOfAlgebraic K L) = Module.finrank K L := by sorry

-- @@v2-0107|IsPGroup.isMulCommutative_of_card_eq_prime_sq|tc-group-to-divisionmonoid
example : ∀ {p : ℕ} {G : Type u_1} [inst : DivisionMonoid G] [Fact (Nat.Prime p)], Nat.card G = p ^ 2 → IsMulCommutative G := by sorry

-- @@v2-0108|IsPGroup.isMulCommutative_of_card_eq_prime_sq|tc-group-to-monoid
example : ∀ {p : ℕ} {G : Type u_1} [inst : Monoid G] [Fact (Nat.Prime p)], Nat.card G = p ^ 2 → IsMulCommutative G := by sorry

-- @@v2-0109|minpoly.irreducible|tc-isdomain-to-nozerodivisors
example : ∀ {A : Type u_1} {B : Type u_2} [inst : CommRing A] [inst_1 : Ring B] [inst_2 : Algebra A B] {x : B} [NoZeroDivisors A]
  [IsDomain B], IsIntegral A x → Irreducible (minpoly A x) := by sorry

-- @@v2-0110|Ideal.Quotient.isUnit_mk_pow_of_notMem|rw-ideal-twosided
example : ∀ {S : Type u_1} [inst : Ring S] (I : Ideal S) [I.IsTwoSided] [I.IsMaximal] {n : ℕ} {x : S},
  x ∉ I → IsUnit ((Ideal.Quotient.mk (I ^ n)) x) := by sorry

-- @@v2-0111|Polynomial.card_roots_sub_C'|rw-roots-to-evalset
example : ∀ {R : Type u} [inst : Ring R] {p : Polynomial R} {a : R},
 0 < p.degree → (p - Polynomial.C a).roots.card ≤ p.natDegree := by sorry

-- @@v2-0114|FixedPoints.finrank_le_card|tc-field-to-commring-domain
example : ∀ (G : Type u) [inst : Group G] (F : Type v) [inst_1 : CommRing F] [IsDomain F] [inst_2 : MulSemiringAction G F] [inst_3 : Fintype G],
  Module.finrank (↥(FixedPoints.subfield G F)) F ≤ Fintype.card G := by sorry

-- @@v2-0115|FixedPoints.finrank_le_card|tc-field-to-divisionring
example : ∀ (G : Type u) [inst : Group G] (F : Type v) [inst_1 : DivisionRing F] [inst_2 : MulSemiringAction G F] [inst_3 : Fintype G],
  Module.finrank (↥(FixedPoints.subfield G F)) F ≤ Fintype.card G := by sorry

-- @@v2-0121|Ideal.Quotient.maximal_of_isField|rw-ideal-twosided
example : ∀ {R : Type u_4} [inst : Ring R] (I : Ideal R) [I.IsTwoSided], IsField (R ⧸ I) → I.IsMaximal := by sorry
