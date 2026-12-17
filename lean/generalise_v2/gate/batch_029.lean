import Mathlib

-- CANDIDATE v2-0435|Polynomial.degree_pos_of_irreducible|tc-field-to-commring-domain
example : ∀ {R : Type u} [inst : CommRing R] {p : Polynomial R}, Irreducible p → 0 < p.degree := by sorry

-- CANDIDATE v2-0436|Polynomial.degree_pos_of_irreducible|tc-field-to-divisionring
example : ∀ {R : Type u} [inst : DivisionRing R] {p : Polynomial R}, Irreducible p → 0 < p.degree := by sorry

-- CANDIDATE v2-0437|orderOf_dvd_card|tc-group-to-divisionmonoid
example : ∀ {G : Type u_1} [inst : DivisionMonoid G] [inst_1 : Fintype G] {x : G}, orderOf x ∣ Fintype.card G := by sorry

-- CANDIDATE v2-0438|orderOf_dvd_card|tc-group-to-monoid
example : ∀ {G : Type u_1} [inst : Monoid G] [inst_1 : Fintype G] {x : G}, orderOf x ∣ Fintype.card G := by sorry

-- CANDIDATE v2-0439|Polynomial.card_roots_map_le_natDegree|tc-isdomain-to-nozerodivisors
example : ∀ {A : Type u_3} {B : Type u_4} [inst : Semiring A] [inst_1 : CommRing B] [inst_2 : NoZeroDivisors B] {f : A →+* B}
  (p : Polynomial A), (Polynomial.map f p).roots.card ≤ p.natDegree := by sorry

-- CANDIDATE v2-0440|Polynomial.Chebyshev.derivative_T_eval_one|tc-commring-to-ring
example : ∀ {R : Type u_1} [inst : Ring R] (n : ℤ),
  Polynomial.eval 1 (Polynomial.derivative (Polynomial.Chebyshev.T R n)) = ↑n ^ 2 := by sorry

-- CANDIDATE v2-0441|Polynomial.div.eq_1|tc-field-to-commring-domain
example : ∀ {R : Type u} [inst : CommRing R] (p q : Polynomial R),
  p.div q = Polynomial.C q.leadingCoeff⁻¹ * (p /ₘ (q * Polynomial.C q.leadingCoeff⁻¹)) := by sorry

-- CANDIDATE v2-0442|Polynomial.div.eq_1|tc-field-to-divisionring
example : ∀ {R : Type u} [inst : DivisionRing R] (p q : Polynomial R),
  p.div q = Polynomial.C q.leadingCoeff⁻¹ * (p /ₘ (q * Polynomial.C q.leadingCoeff⁻¹)) := by sorry

-- CANDIDATE v2-0443|orderOf_inv|tc-group-to-divisionmonoid
example : ∀ {G : Type u_1} [inst : DivisionMonoid G] (x : G), orderOf x⁻¹ = orderOf x := by sorry

-- CANDIDATE v2-0444|orderOf_inv|tc-group-to-monoid
example : ∀ {G : Type u_1} [inst : Monoid G] (x : G), orderOf x⁻¹ = orderOf x := by sorry

-- CANDIDATE v2-0445|Polynomial.card_roots_sub_C|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u} [inst : CommRing R] [inst_1 : NoZeroDivisors R] {p : Polynomial R} {a : R},
  0 < p.degree → ↑(p - Polynomial.C a).roots.card ≤ p.degree := by sorry

-- CANDIDATE v2-0446|Polynomial.Chebyshev.derivative_U_eval_one|tc-commring-to-ring
example : ∀ {R : Type u_1} [inst : Ring R] (n : ℤ),
  3 * Polynomial.eval 1 (Polynomial.derivative (Polynomial.Chebyshev.U R n)) = (↑n + 2) * (↑n + 1) * ↑n := by sorry

-- CANDIDATE v2-0447|Polynomial.divByMonic_eq_div|tc-field-to-commring-domain
example : ∀ {R : Type u} [inst : CommRing R] {q : Polynomial R} (p : Polynomial R), q.Monic → p /ₘ q = p / q := by sorry

-- CANDIDATE v2-0448|Polynomial.divByMonic_eq_div|tc-field-to-divisionring
example : ∀ {R : Type u} [inst : DivisionRing R] {q : Polynomial R} (p : Polynomial R), q.Monic → p /ₘ q = p / q := by sorry

-- CANDIDATE v2-0449|Polynomial.disjoint_ker_aeval_of_isCoprime|tc-group-to-divisionmonoid
example : ∀ {R : Type u} {M : Type w} [inst : CommRing R] [inst_1 : AddCommDivisionMonoid M] [inst_2 : _root_.Module R M] (f : M →ₗ[R] M)
  {p q : Polynomial R}, IsCoprime p q → Disjoint ((Polynomial.aeval f) p).ker ((Polynomial.aeval f) q).ker := by sorry
