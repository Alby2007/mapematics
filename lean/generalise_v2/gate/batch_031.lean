import Mathlib

-- CANDIDATE v2-0465|Polynomial.div_def|tc-field-to-commring-domain
example : ∀ {R : Type u} [inst : CommRing R] {p q : Polynomial R},
  p / q = Polynomial.C q.leadingCoeff⁻¹ * (p /ₘ (q * Polynomial.C q.leadingCoeff⁻¹)) := by sorry

-- CANDIDATE v2-0466|Polynomial.div_def|tc-field-to-divisionring
example : ∀ {R : Type u} [inst : DivisionRing R] {p q : Polynomial R},
  p / q = Polynomial.C q.leadingCoeff⁻¹ * (p /ₘ (q * Polynomial.C q.leadingCoeff⁻¹)) := by sorry

-- CANDIDATE v2-0467|Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime|tc-group-to-divisionmonoid
example : ∀ {R : Type u} {M : Type w} [inst : CommRing R] [inst_1 : AddCommDivisionMonoid M] [inst_2 : _root_.Module R M] (f : M →ₗ[R] M)
  {p q : Polynomial R},
  IsCoprime p q → ((Polynomial.aeval f) p).ker ⊔ ((Polynomial.aeval f) q).ker = ((Polynomial.aeval f) (p * q)).ker := by sorry

-- CANDIDATE v2-0468|Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime|tc-group-to-monoid
example : ∀ {R : Type u} {M : Type w} [inst : CommRing R] [inst_1 : AddCommMonoid M] [inst_2 : _root_.Module R M] (f : M →ₗ[R] M)
  {p q : Polynomial R},
  IsCoprime p q → ((Polynomial.aeval f) p).ker ⊔ ((Polynomial.aeval f) q).ker = ((Polynomial.aeval f) (p * q)).ker := by sorry

-- CANDIDATE v2-0469|Polynomial.count_map_roots_of_injective|tc-isdomain-to-nozerodivisors
example : ∀ {A : Type u_1} {B : Type u_2} [inst : CommRing A] [inst_1 : CommRing B] [inst_2 : NoZeroDivisors A] [inst_3 : DecidableEq B]
  (p : Polynomial A) {f : A →+* B},
  Function.Injective ⇑f →
    ∀ (b : B), Multiset.count b (Multiset.map (⇑f) p.roots) ≤ Polynomial.rootMultiplicity b (Polynomial.map f p) := by sorry

-- CANDIDATE v2-0470|Polynomial.Chebyshev.iterate_derivative_U_eval_one|tc-commring-to-ring
example : ∀ {R : Type u_1} [inst : Ring R] (n : ℤ) (k : ℕ),
  ↑(∏ l ∈ Finset.range k, (2 * l + 3)) * Polynomial.eval 1 ((⇑Polynomial.derivative)^[k] (Polynomial.Chebyshev.U R n)) =
    ↑(∏ l ∈ Finset.range k, ((n + 1) ^ 2 - (↑l + 1) ^ 2)) * (↑n + 1) := by sorry

-- CANDIDATE v2-0471|Polynomial.div_eq_zero_iff|tc-field-to-commring-domain
example : ∀ {R : Type u} [inst : CommRing R] {p q : Polynomial R}, q ≠ 0 → (p / q = 0 ↔ p.degree < q.degree) := by sorry

-- CANDIDATE v2-0472|Polynomial.div_eq_zero_iff|tc-field-to-divisionring
example : ∀ {R : Type u} [inst : DivisionRing R] {p q : Polynomial R}, q ≠ 0 → (p / q = 0 ↔ p.degree < q.degree) := by sorry

-- CANDIDATE v2-0473|Polynomial.sup_ker_aeval_le_ker_aeval_mul|tc-group-to-divisionmonoid
example : ∀ {R : Type u} {M : Type w} [inst : CommRing R] [inst_1 : AddCommDivisionMonoid M] [inst_2 : _root_.Module R M] {f : M →ₗ[R] M}
  {p q : Polynomial R}, ((Polynomial.aeval f) p).ker ⊔ ((Polynomial.aeval f) q).ker ≤ ((Polynomial.aeval f) (p * q)).ker := by sorry

-- CANDIDATE v2-0474|Polynomial.sup_ker_aeval_le_ker_aeval_mul|tc-group-to-monoid
example : ∀ {R : Type u} {M : Type w} [inst : CommRing R] [inst_1 : AddCommMonoid M] [inst_2 : _root_.Module R M] {f : M →ₗ[R] M}
  {p q : Polynomial R}, ((Polynomial.aeval f) p).ker ⊔ ((Polynomial.aeval f) q).ker ≤ ((Polynomial.aeval f) (p * q)).ker := by sorry

-- CANDIDATE v2-0475|Polynomial.count_roots|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u} {a : R} [inst : CommRing R] [inst_1 : NoZeroDivisors R] [inst_2 : DecidableEq R] (p : Polynomial R),
  Multiset.count a p.roots = Polynomial.rootMultiplicity a p := by sorry

-- CANDIDATE v2-0476|Polynomial.Chebyshev.iterate_derivative_U_eval_one_recurrence|tc-commring-to-ring
example : ∀ {R : Type u_1} [inst : Ring R] (n : ℤ) (k : ℕ),
  (2 * ↑k + 3) * Polynomial.eval 1 ((⇑Polynomial.derivative)^[k + 1] (Polynomial.Chebyshev.U R n)) =
    ((↑n + 1) ^ 2 - (↑k + 1) ^ 2) * Polynomial.eval 1 ((⇑Polynomial.derivative)^[k] (Polynomial.Chebyshev.U R n)) := by sorry

-- CANDIDATE v2-0477|Polynomial.dvd_C_mul|tc-field-to-commring-domain
example : ∀ {R : Type u} {a : R} [inst : CommRing R] {p q : Polynomial R}, a ≠ 0 → (p ∣ Polynomial.C a * q ↔ p ∣ q) := by sorry

-- CANDIDATE v2-0478|Polynomial.dvd_C_mul|tc-field-to-divisionring
example : ∀ {R : Type u} {a : R} [inst : DivisionRing R] {p q : Polynomial R}, a ≠ 0 → (p ∣ Polynomial.C a * q ↔ p ∣ q) := by sorry

-- CANDIDATE v2-0479|Submodule.comap_smul_top_of_surjective|tc-group-to-divisionmonoid
example : ∀ {R : Type u_1} [inst : Semiring R] {M : Type u_2} {N : Type u_3} [inst_1 : AddCommDivisionMonoid M] [inst_2 : AddCommGroup N]
  [inst_3 : _root_.Module R M] [inst_4 : _root_.Module R N] (I : Ideal R) (f : M →ₗ[R] N),
  Function.Surjective ⇑f → Submodule.comap f (I • ⊤) = I • ⊤ ⊔ f.ker := by sorry
