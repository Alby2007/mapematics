import Mathlib

-- CANDIDATE v2-0090|Polynomial.sup_ker_aeval_le_ker_aeval_mul|tc-commgroup-to-group
example : ∀ {R : Type u} {M : Type w} [inst : CommRing R] [inst_1 : AddGroup M] [inst_2 : _root_.Module R M] {f : M →ₗ[R] M}
  {p q : Polynomial R}, ((Polynomial.aeval f) p).ker ⊔ ((Polynomial.aeval f) q).ker ≤ ((Polynomial.aeval f) (p * q)).ker := by sorry

-- CANDIDATE v2-0091|Polynomial.modByMonic_X_sub_C_eq_C_eval|tc-commring-to-ring
example : ∀ {R : Type u} [inst : Ring R] (p : Polynomial R) (a : R),
  p %ₘ (Polynomial.X - Polynomial.C a) = Polynomial.C (Polynomial.eval a p) := by sorry

-- CANDIDATE v2-0092|FiniteField.nonempty_algHom_iff_finrank_dvd|tc-field-to-commring-domain
example : ∀ {F : Type u_3} {K : Type u_4} {L : Type u_5} [inst : CommRing F] [inst_1 : Field K] [inst_2 : Algebra F K]
  [inst_3 : Field L] [inst_4 : Algebra F L] [Finite L], Nonempty (K →ₐ[F] L) ↔ Module.finrank F K ∣ Module.finrank F L := by sorry

-- CANDIDATE v2-0093|FiniteField.nonempty_algHom_iff_finrank_dvd|tc-field-to-divisionring
example : ∀ {F : Type u_3} {K : Type u_4} {L : Type u_5} [inst : DivisionRing F] [inst_1 : Field K] [inst_2 : Algebra F K]
  [inst_3 : Field L] [inst_4 : Algebra F L] [Finite L], Nonempty (K →ₐ[F] L) ↔ Module.finrank F K ∣ Module.finrank F L := by sorry

-- CANDIDATE v2-0094|FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic|tc-finite-drop
example : ∀ (K : Type u_1) [inst : Field K] (L : Type u_3) [inst_2 : Field L] [inst_3 : Algebra K L] [inst_4 : Finite L], orderOf (FiniteField.frobeniusAlgEquivOfAlgebraic K L) = Module.finrank K L := by sorry

-- CANDIDATE v2-0095|exists_prime_orderOf_dvd_card|tc-finite-drop-guarded
example : ∀ {G : Type u_3} [inst : Group G] (p : ℕ) [hp : Fact (Nat.Prime p)], p ∣ Fintype.card G → ∃ x, orderOf x = p := by sorry

-- CANDIDATE v2-0096|IsPGroup.iff_card|tc-group-to-divisionmonoid
example : ∀ {p : ℕ} {G : Type u_1} [inst : DivisionMonoid G] [Fact (Nat.Prime p)] [Finite G], IsPGroup p G ↔ ∃ n, Nat.card G = p ^ n := by sorry

-- CANDIDATE v2-0097|IsPGroup.iff_card|tc-group-to-monoid
example : ∀ {p : ℕ} {G : Type u_1} [inst : Monoid G] [Fact (Nat.Prime p)] [Finite G], IsPGroup p G ↔ ∃ n, Nat.card G = p ^ n := by sorry

-- CANDIDATE v2-0098|num_dvd_of_is_root|tc-isdomain-to-nozerodivisors
example : ∀ {A : Type u_1} {K : Type u_2} [inst : CommRing A] [inst_1 : NoZeroDivisors A] [inst_2 : UniqueFactorizationMonoid A]
  [inst_3 : Field K] [inst_4 : Algebra A K] [inst_5 : IsFractionRing A K] {p : Polynomial A} {r : K},
  (Polynomial.aeval r) p = 0 → IsFractionRing.num A r ∣ p.coeff 0 := by sorry

-- CANDIDATE v2-0099|Ideal.Quotient.isUnit_mk_pow_iff_notMem|rw-ideal-twosided
example : ∀ {S : Type u_1} [inst : Ring S] (I : Ideal S) [I.IsTwoSided] [I.IsMaximal] {n : ℕ},
  n ≠ 0 → ∀ {x : S}, IsUnit ((Ideal.Quotient.mk (I ^ n)) x) ↔ x ∉ I := by sorry

-- CANDIDATE v2-0100|Polynomial.card_roots_sub_C|rw-roots-to-evalset
example : ∀ {R : Type u} [inst : Ring R] {p : Polynomial R} {a : R},
 0 < p.degree → ↑(p - Polynomial.C a).roots.card ≤ p.degree := by sorry

-- CANDIDATE v2-0101|Submodule.comap_smul_top_of_surjective|tc-commgroup-to-group
example : ∀ {R : Type u_1} [inst : Semiring R] {M : Type u_2} {N : Type u_3} [inst_1 : AddGroup M] [inst_2 : AddCommGroup N]
  [inst_3 : _root_.Module R M] [inst_4 : _root_.Module R N] (I : Ideal R) (f : M →ₗ[R] N),
  Function.Surjective ⇑f → Submodule.comap f (I • ⊤) = I • ⊤ ⊔ f.ker := by sorry

-- CANDIDATE v2-0102|den_dvd_of_is_root|tc-commring-to-ring
example : ∀ {A : Type u_1} {K : Type u_2} [inst : Ring A] [inst_1 : IsDomain A] [inst_2 : UniqueFactorizationMonoid A]
  [inst_3 : Field K] [inst_4 : Algebra A K] [inst_5 : IsFractionRing A K] {p : Polynomial A} {r : K},
  (Polynomial.aeval r) p = 0 → ↑(IsFractionRing.den A r) ∣ p.leadingCoeff := by sorry

-- CANDIDATE v2-0103|FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic|tc-field-to-commring-domain
example : ∀ (K : Type u_1) [inst : CommRing K] [inst_1 : Fintype K] (L : Type u_3) [inst_2 : Field L] [inst_3 : Algebra K L]
  [inst_4 : Finite L], orderOf (FiniteField.frobeniusAlgEquivOfAlgebraic K L) = Module.finrank K L := by sorry

-- CANDIDATE v2-0104|FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic|tc-field-to-divisionring
example : ∀ (K : Type u_1) [inst : DivisionRing K] [inst_1 : Fintype K] (L : Type u_3) [inst_2 : Field L] [inst_3 : Algebra K L]
  [inst_4 : Finite L], orderOf (FiniteField.frobeniusAlgEquivOfAlgebraic K L) = Module.finrank K L := by sorry
