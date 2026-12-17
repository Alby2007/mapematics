import Mathlib

-- @@v2-0475|Polynomial.count_roots|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u} {a : R} [inst : CommRing R] [inst_1 : NoZeroDivisors R] [inst_2 : DecidableEq R] (p : Polynomial R),
  Multiset.count a p.roots = Polynomial.rootMultiplicity a p := by sorry

-- @@v2-0476|Polynomial.Chebyshev.iterate_derivative_U_eval_one_recurrence|tc-commring-to-ring
example : ∀ {R : Type u_1} [inst : Ring R] (n : ℤ) (k : ℕ),
  (2 * ↑k + 3) * Polynomial.eval 1 ((⇑Polynomial.derivative)^[k + 1] (Polynomial.Chebyshev.U R n)) =
    ((↑n + 1) ^ 2 - (↑k + 1) ^ 2) * Polynomial.eval 1 ((⇑Polynomial.derivative)^[k] (Polynomial.Chebyshev.U R n)) := by sorry

-- @@v2-0477|Polynomial.dvd_C_mul|tc-field-to-commring-domain
example : ∀ {R : Type u} {a : R} [inst : CommRing R] [IsDomain R] {p q : Polynomial R}, a ≠ 0 → (p ∣ Polynomial.C a * q ↔ p ∣ q) := by sorry

-- @@v2-0478|Polynomial.dvd_C_mul|tc-field-to-divisionring
example : ∀ {R : Type u} {a : R} [inst : DivisionRing R] {p q : Polynomial R}, a ≠ 0 → (p ∣ Polynomial.C a * q ↔ p ∣ q) := by sorry
