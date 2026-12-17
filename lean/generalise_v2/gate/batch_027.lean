import Mathlib

-- CANDIDATE v2-0405|Polynomial.degree_add_div|tc-field-to-commring-domain
example : ∀ {R : Type u} [inst : CommRing R] {p q : Polynomial R}, q ≠ 0 → q.degree ≤ p.degree → q.degree + (p / q).degree = p.degree := by sorry

-- CANDIDATE v2-0406|Polynomial.degree_add_div|tc-field-to-divisionring
example : ∀ {R : Type u} [inst : DivisionRing R] {p q : Polynomial R}, q ≠ 0 → q.degree ≤ p.degree → q.degree + (p / q).degree = p.degree := by sorry

-- CANDIDATE v2-0407|Subgroup.zpowers_inv|tc-group-to-divisionmonoid
example : ∀ {G : Type u_1} [inst : DivisionMonoid G] {g : G}, Subgroup.zpowers g⁻¹ = Subgroup.zpowers g := by sorry

-- CANDIDATE v2-0408|Subgroup.zpowers_inv|tc-group-to-monoid
example : ∀ {G : Type u_1} [inst : Monoid G] {g : G}, Subgroup.zpowers g⁻¹ = Subgroup.zpowers g := by sorry

-- CANDIDATE v2-0409|Polynomial.card_roots_X_pow_sub_C|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u} [inst : CommRing R] [inst_1 : NoZeroDivisors R] {n : ℕ},
  0 < n → ∀ (a : R), (Polynomial.X ^ n - Polynomial.C a).roots.card ≤ n := by sorry

-- CANDIDATE v2-0410|Polynomial.Chebyshev.algebraMap_eval_U|tc-commring-to-ring
example : ∀ {R : Type u_1} {R' : Type u_2} [inst : Ring R] [inst_1 : CommRing R'] [inst_2 : Algebra R R'] (x : R) (n : ℤ),
  (algebraMap R R') (Polynomial.eval x (Polynomial.Chebyshev.U R n)) =
    Polynomial.eval ((algebraMap R R') x) (Polynomial.Chebyshev.U R' n) := by sorry

-- CANDIDATE v2-0411|Polynomial.degree_div_le|tc-field-to-commring-domain
example : ∀ {R : Type u} [inst : CommRing R] (p q : Polynomial R), (p / q).degree ≤ p.degree := by sorry

-- CANDIDATE v2-0412|Polynomial.degree_div_le|tc-field-to-divisionring
example : ∀ {R : Type u} [inst : DivisionRing R] (p q : Polynomial R), (p / q).degree ≤ p.degree := by sorry

-- CANDIDATE v2-0413|card_alternatingGroup|tc-group-to-divisionmonoid
example : ∀ {α : Type u_1} [inst : Fintype α] [inst_1 : DecidableEq α] [Nontrivial α],
  Fintype.card ↥(alternatingDivisionMonoid α) = (Fintype.card α).factorial / 2 := by sorry

-- CANDIDATE v2-0414|card_alternatingGroup|tc-group-to-monoid
example : ∀ {α : Type u_1} [inst : Fintype α] [inst_1 : DecidableEq α] [Nontrivial α],
  Fintype.card ↥(alternatingMonoid α) = (Fintype.card α).factorial / 2 := by sorry

-- CANDIDATE v2-0415|Polynomial.card_roots_le_map|tc-isdomain-to-nozerodivisors
example : ∀ {A : Type u_1} {B : Type u_2} [inst : CommRing A] [inst_1 : CommRing B] [inst_2 : NoZeroDivisors A] [inst_3 : IsDomain B]
  {p : Polynomial A} {f : A →+* B}, Polynomial.map f p ≠ 0 → p.roots.card ≤ (Polynomial.map f p).roots.card := by sorry

-- CANDIDATE v2-0416|Polynomial.Chebyshev.degree_T|tc-commring-to-ring
example : ∀ (R : Type u_1) [inst : Ring R] [IsDomain R] [NeZero 2] (n : ℤ), (Polynomial.Chebyshev.T R n).degree = ↑n.natAbs := by sorry

-- CANDIDATE v2-0417|Polynomial.degree_div_lt|tc-field-to-commring-domain
example : ∀ {R : Type u} [inst : CommRing R] {p q : Polynomial R}, p ≠ 0 → 0 < q.degree → (p / q).degree < p.degree := by sorry

-- CANDIDATE v2-0418|Polynomial.degree_div_lt|tc-field-to-divisionring
example : ∀ {R : Type u} [inst : DivisionRing R] {p q : Polynomial R}, p ≠ 0 → 0 < q.degree → (p / q).degree < p.degree := by sorry

-- CANDIDATE v2-0419|eq_mul_inv_iff_mul_eq|tc-group-to-divisionmonoid
example : ∀ {G : Type u_3} [inst : DivisionMonoid G] {a b c : G}, a = b * c⁻¹ ↔ a * c = b := by sorry
