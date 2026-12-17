import Mathlib

-- CANDIDATE v2-0450|Polynomial.disjoint_ker_aeval_of_isCoprime|tc-group-to-monoid
example : ∀ {R : Type u} {M : Type w} [inst : CommRing R] [inst_1 : AddCommMonoid M] [inst_2 : _root_.Module R M] (f : M →ₗ[R] M)
  {p q : Polynomial R}, IsCoprime p q → Disjoint ((Polynomial.aeval f) p).ker ((Polynomial.aeval f) q).ker := by sorry

-- CANDIDATE v2-0451|Polynomial.card_roots_sub_C'|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u} [inst : CommRing R] [inst_1 : NoZeroDivisors R] {p : Polynomial R} {a : R},
  0 < p.degree → (p - Polynomial.C a).roots.card ≤ p.natDegree := by sorry

-- CANDIDATE v2-0452|Polynomial.Chebyshev.iterate_derivative_T_eval_one|tc-commring-to-ring
example : ∀ {R : Type u_1} [inst : Ring R] (n : ℤ) (k : ℕ),
  ↑(∏ l ∈ Finset.range k, (2 * l + 1)) * Polynomial.eval 1 ((⇑Polynomial.derivative)^[k] (Polynomial.Chebyshev.T R n)) =
    ↑(∏ l ∈ Finset.range k, (n ^ 2 - ↑l ^ 2)) := by sorry

-- CANDIDATE v2-0453|Polynomial.div_C|tc-field-to-commring-domain
example : ∀ {R : Type u} {a : R} [inst : CommRing R] {p : Polynomial R}, p / Polynomial.C a = p * Polynomial.C a⁻¹ := by sorry

-- CANDIDATE v2-0454|Polynomial.div_C|tc-field-to-divisionring
example : ∀ {R : Type u} {a : R} [inst : DivisionRing R] {p : Polynomial R}, p / Polynomial.C a = p * Polynomial.C a⁻¹ := by sorry

-- CANDIDATE v2-0455|Polynomial.linearIndependent_powers_iff_aeval|tc-group-to-divisionmonoid
example : ∀ {R : Type u} {M : Type w} [inst : CommRing R] [inst_1 : AddCommDivisionMonoid M] [inst_2 : _root_.Module R M] (f : M →ₗ[R] M)
  (v : M), (LinearIndependent R fun n => (f ^ n) v) ↔ ∀ (p : Polynomial R), ((Polynomial.aeval f) p) v = 0 → p = 0 := by sorry

-- CANDIDATE v2-0456|Polynomial.linearIndependent_powers_iff_aeval|tc-group-to-monoid
example : ∀ {R : Type u} {M : Type w} [inst : CommRing R] [inst_1 : AddCommMonoid M] [inst_2 : _root_.Module R M] (f : M →ₗ[R] M)
  (v : M), (LinearIndependent R fun n => (f ^ n) v) ↔ ∀ (p : Polynomial R), ((Polynomial.aeval f) p) v = 0 → p = 0 := by sorry

-- CANDIDATE v2-0457|Polynomial.coeff_eq_esymm_roots_of_card|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u_1} [inst : CommRing R] [inst_1 : NoZeroDivisors R] {p : Polynomial R},
  p.roots.card = p.natDegree →
    ∀ {k : ℕ}, k ≤ p.natDegree → p.coeff k = p.leadingCoeff * (-1) ^ (p.natDegree - k) * p.roots.esymm (p.natDegree - k) := by sorry

-- CANDIDATE v2-0458|Polynomial.Chebyshev.iterate_derivative_T_eval_one_recurrence|tc-commring-to-ring
example : ∀ {R : Type u_1} [inst : Ring R] (n : ℤ) (k : ℕ),
  (2 * ↑k + 1) * Polynomial.eval 1 ((⇑Polynomial.derivative)^[k + 1] (Polynomial.Chebyshev.T R n)) =
    (↑n ^ 2 - ↑k ^ 2) * Polynomial.eval 1 ((⇑Polynomial.derivative)^[k] (Polynomial.Chebyshev.T R n)) := by sorry

-- CANDIDATE v2-0459|Polynomial.div_C_mul|tc-field-to-commring-domain
example : ∀ {R : Type u} {a : R} [inst : CommRing R] {p q : Polynomial R}, p / (Polynomial.C a * q) = Polynomial.C a⁻¹ * (p / q) := by sorry

-- CANDIDATE v2-0460|Polynomial.div_C_mul|tc-field-to-divisionring
example : ∀ {R : Type u} {a : R} [inst : DivisionRing R] {p q : Polynomial R}, p / (Polynomial.C a * q) = Polynomial.C a⁻¹ * (p / q) := by sorry

-- CANDIDATE v2-0461|Polynomial.sup_aeval_range_eq_top_of_isCoprime|tc-group-to-divisionmonoid
example : ∀ {R : Type u} {M : Type w} [inst : CommRing R] [inst_1 : AddCommDivisionMonoid M] [inst_2 : _root_.Module R M] (f : M →ₗ[R] M)
  {p q : Polynomial R}, IsCoprime p q → ((Polynomial.aeval f) p).range ⊔ ((Polynomial.aeval f) q).range = ⊤ := by sorry

-- CANDIDATE v2-0462|Polynomial.sup_aeval_range_eq_top_of_isCoprime|tc-group-to-monoid
example : ∀ {R : Type u} {M : Type w} [inst : CommRing R] [inst_1 : AddCommMonoid M] [inst_2 : _root_.Module R M] (f : M →ₗ[R] M)
  {p q : Polynomial R}, IsCoprime p q → ((Polynomial.aeval f) p).range ⊔ ((Polynomial.aeval f) q).range = ⊤ := by sorry

-- CANDIDATE v2-0463|Polynomial.count_map_roots|tc-isdomain-to-nozerodivisors
example : ∀ {A : Type u_1} {B : Type u_2} [inst : CommRing A] [inst_1 : CommRing B] [inst_2 : NoZeroDivisors A] [inst_3 : DecidableEq B]
  {p : Polynomial A} {f : A →+* B},
  Polynomial.map f p ≠ 0 →
    ∀ (b : B), Multiset.count b (Multiset.map (⇑f) p.roots) ≤ Polynomial.rootMultiplicity b (Polynomial.map f p) := by sorry

-- CANDIDATE v2-0464|Polynomial.Chebyshev.iterate_derivative_T_eval_zero_recurrence|tc-commring-to-ring
example : ∀ {R : Type u_1} [inst : Ring R] (n : ℤ) (k : ℕ),
  Polynomial.eval 0 ((⇑Polynomial.derivative)^[k + 2] (Polynomial.Chebyshev.T R n)) =
    -(↑n ^ 2 - ↑k ^ 2) * Polynomial.eval 0 ((⇑Polynomial.derivative)^[k] (Polynomial.Chebyshev.T R n)) := by sorry
