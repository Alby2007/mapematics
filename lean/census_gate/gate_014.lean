import Mathlib

-- @@v2-0419|eq_mul_inv_iff_mul_eq|tc-group-to-divisionmonoid
example : ∀ {G : Type u_3} [inst : DivisionMonoid G] {a b c : G}, a = b * c⁻¹ ↔ a * c = b := by sorry

-- @@v2-0421|Polynomial.card_roots_le_map_of_injective|tc-isdomain-to-nozerodivisors
example : ∀ {A : Type u_1} {B : Type u_2} [inst : CommRing A] [inst_1 : CommRing B] [inst_2 : NoZeroDivisors A] [inst_3 : IsDomain B]
  {p : Polynomial A} {f : A →+* B}, Function.Injective ⇑f → p.roots.card ≤ (Polynomial.map f p).roots.card := by sorry

-- @@v2-0425|isCyclic_of_surjective|tc-group-to-divisionmonoid
example : ∀ {G : Type u_2} {G' : Type u_3} [inst : DivisionMonoid G] [inst_1 : Group G'] {F : Type u_4} [hH : IsCyclic G']
  [inst_2 : FunLike F G' G] [MonoidHomClass F G' G] (f : F), Function.Surjective ⇑f → IsCyclic G := by sorry

-- @@v2-0426|isCyclic_of_surjective|tc-group-to-monoid
example : ∀ {G : Type u_2} {G' : Type u_3} [inst : Monoid G] [inst_1 : Group G'] {F : Type u_4} [hH : IsCyclic G']
  [inst_2 : FunLike F G' G] [MonoidHomClass F G' G] (f : F), Function.Surjective ⇑f → IsCyclic G := by sorry

-- @@v2-0433|Polynomial.card_roots_map_le_degree|tc-isdomain-to-nozerodivisors
example : ∀ {A : Type u_3} {B : Type u_4} [inst : Semiring A] [inst_1 : CommRing B] [inst_2 : NoZeroDivisors B] {f : A →+* B}
  (p : Polynomial A), p ≠ 0 → ↑(Polynomial.map f p).roots.card ≤ p.degree := by sorry

-- @@v2-0434|Polynomial.Chebyshev.degree_U_of_ne_neg_one|tc-commring-to-ring
example : ∀ (R : Type u_1) [inst : Ring R] [IsDomain R] [NeZero 2] (n : ℤ),
  n ≠ -1 → (Polynomial.Chebyshev.U R n).degree = ↑((n + 1).natAbs - 1) := by sorry

-- @@v2-0435|Polynomial.degree_pos_of_irreducible|tc-field-to-commring-domain
example : ∀ {R : Type u} [inst : CommRing R] [IsDomain R] {p : Polynomial R}, Irreducible p → 0 < p.degree := by sorry

-- @@v2-0436|Polynomial.degree_pos_of_irreducible|tc-field-to-divisionring
example : ∀ {R : Type u} [inst : DivisionRing R] {p : Polynomial R}, Irreducible p → 0 < p.degree := by sorry

-- @@v2-0437|orderOf_dvd_card|tc-group-to-divisionmonoid
example : ∀ {G : Type u_1} [inst : DivisionMonoid G] [inst_1 : Fintype G] {x : G}, orderOf x ∣ Fintype.card G := by sorry

-- @@v2-0438|orderOf_dvd_card|tc-group-to-monoid
example : ∀ {G : Type u_1} [inst : Monoid G] [inst_1 : Fintype G] {x : G}, orderOf x ∣ Fintype.card G := by sorry

-- @@v2-0439|Polynomial.card_roots_map_le_natDegree|tc-isdomain-to-nozerodivisors
example : ∀ {A : Type u_3} {B : Type u_4} [inst : Semiring A] [inst_1 : CommRing B] [inst_2 : NoZeroDivisors B] {f : A →+* B}
  (p : Polynomial A), (Polynomial.map f p).roots.card ≤ p.natDegree := by sorry

-- @@v2-0440|Polynomial.Chebyshev.derivative_T_eval_one|tc-commring-to-ring
example : ∀ {R : Type u_1} [inst : Ring R] (n : ℤ),
  Polynomial.eval 1 (Polynomial.derivative (Polynomial.Chebyshev.T R n)) = ↑n ^ 2 := by sorry

-- @@v2-0443|orderOf_inv|tc-group-to-divisionmonoid
example : ∀ {G : Type u_1} [inst : DivisionMonoid G] (x : G), orderOf x⁻¹ = orderOf x := by sorry

-- @@v2-0445|Polynomial.card_roots_sub_C|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u} [inst : CommRing R] [inst_1 : NoZeroDivisors R] {p : Polynomial R} {a : R},
  0 < p.degree → ↑(p - Polynomial.C a).roots.card ≤ p.degree := by sorry

-- @@v2-0446|Polynomial.Chebyshev.derivative_U_eval_one|tc-commring-to-ring
example : ∀ {R : Type u_1} [inst : Ring R] (n : ℤ),
  3 * Polynomial.eval 1 (Polynomial.derivative (Polynomial.Chebyshev.U R n)) = (↑n + 2) * (↑n + 1) * ↑n := by sorry
