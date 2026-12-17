import Mathlib

-- CANDIDATE v2-0279|Polynomial.C_mul_dvd|tc-field-to-commring-domain
example : ∀ {R : Type u} {a : R} [inst : CommRing R] {p q : Polynomial R}, a ≠ 0 → (Polynomial.C a * p ∣ q ↔ p ∣ q) := by
  aesop?

-- CANDIDATE v2-0284|Polynomial.Chebyshev.T_eval_neg|tc-commring-to-ring
example : ∀ (R : Type u_1) [inst : Ring R] (n : ℤ) (x : R),
  Polynomial.eval (-x) (Polynomial.Chebyshev.T R n) = ↑↑n.negOnePow * Polynomial.eval x (Polynomial.Chebyshev.T R n) := by
  aesop?

-- CANDIDATE v2-0109|minpoly.irreducible|tc-isdomain-to-nozerodivisors
example : ∀ {A : Type u_1} {B : Type u_2} [inst : CommRing A] [inst_1 : Ring B] [inst_2 : Algebra A B] {x : B} [NoZeroDivisors A]
  [IsDomain B], IsIntegral A x → Irreducible (minpoly A x) := by
  aesop?

-- CANDIDATE v2-0013|AddCommGroup.equiv_free_prod_directSum_zmod|tc-commgroup-to-group
example : ∀ (G : Type u) [inst : AddGroup G] [hG : AddGroup.FG G],
  ∃ n ι x p,
    ∃ (_ : ∀ (i : ι), Nat.Prime (p i)), ∃ e, Nonempty (G ≃+ (Fin n →₀ ℤ) × DirectSum ι fun i => ZMod (p i ^ e i)) := by
  aesop?

-- CANDIDATE v2-0115|FixedPoints.finrank_le_card|tc-field-to-divisionring
example : ∀ (G : Type u) [inst : Group G] (F : Type v) [inst_1 : DivisionRing F] [inst_2 : MulSemiringAction G F] [inst_3 : Fintype G],
  Module.finrank (↥(FixedPoints.subfield G F)) F ≤ Fintype.card G := by
  aesop?

-- CANDIDATE v2-0450|Polynomial.disjoint_ker_aeval_of_isCoprime|tc-group-to-monoid
example : ∀ {R : Type u} {M : Type w} [inst : CommRing R] [inst_1 : AddCommMonoid M] [inst_2 : _root_.Module R M] (f : M →ₗ[R] M)
  {p q : Polynomial R}, IsCoprime p q → Disjoint ((Polynomial.aeval f) p).ker ((Polynomial.aeval f) q).ker := by
  aesop?

-- CANDIDATE v2-0434|Polynomial.Chebyshev.degree_U_of_ne_neg_one|tc-commring-to-ring
example : ∀ (R : Type u_1) [inst : Ring R] [IsDomain R] [NeZero 2] (n : ℤ),
  n ≠ -1 → (Polynomial.Chebyshev.U R n).degree = ↑((n + 1).natAbs - 1) := by
  aesop?

-- CANDIDATE v2-0114|FixedPoints.finrank_le_card|tc-field-to-commring-domain
example : ∀ (G : Type u) [inst : Group G] (F : Type v) [inst_1 : CommRing F] [inst_2 : MulSemiringAction G F] [inst_3 : Fintype G],
  Module.finrank (↥(FixedPoints.subfield G F)) F ≤ Fintype.card G := by
  aesop?

-- CANDIDATE v2-0259|Polynomial.Monic.isUnit_leadingCoeff_of_dvd|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u} [inst : CommRing R] [NoZeroDivisors R] {a p : Polynomial R}, p.Monic → a ∣ p → IsUnit a.leadingCoeff := by
  aesop?

-- CANDIDATE v2-0230|minpoly.degree_dvd|tc-field-to-commring-domain
example : ∀ {K : Type u} [inst : CommRing K] {L : Type u_3} [inst_1 : Field L] [inst_2 : Algebra K L] {x : L},
  IsIntegral K x → (minpoly K x).natDegree ∣ Module.finrank K L := by
  aesop?
