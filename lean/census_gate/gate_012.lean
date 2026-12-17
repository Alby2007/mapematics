import Mathlib

-- @@v2-0350|Polynomial.Chebyshev.U_eval_zero|tc-commring-to-ring
example : ∀ (R : Type u_1) [inst : Ring R] (n : ℤ),
  Polynomial.eval 0 (Polynomial.Chebyshev.U R n) = ↑(if Even n then ↑(n / 2).negOnePow else 0) := by sorry

-- @@v2-0351|Polynomial.Monic.dvd_of_fraction_map_dvd_fraction_map|tc-field-to-commring-domain
example : ∀ {R : Type u_1} [inst : CommRing R] {K : Type u_2} [inst_1 : CommRing K] [IsDomain K] [inst_2 : Algebra R K] [IsFractionRing R K]
  [IsIntegrallyClosed R] {p q : Polynomial R},
  p.Monic → q.Monic → Polynomial.map (algebraMap R K) q ∣ Polynomial.map (algebraMap R K) p → q ∣ p := by sorry

-- @@v2-0355|Polynomial.aroots_one|tc-isdomain-to-nozerodivisors
example : ∀ {S : Type v} {T : Type w} [inst : CommRing T] [inst_1 : CommRing S] [inst_2 : NoZeroDivisors S] [inst_3 : Algebra T S],
  Polynomial.aroots 1 S = 0 := by sorry

-- @@v2-0356|Polynomial.Chebyshev.U_eval_zero_of_even|tc-commring-to-ring
example : ∀ (R : Type u_1) [inst : Ring R] {n : ℤ},
  Even n → Polynomial.eval 0 (Polynomial.Chebyshev.U R n) = ↑↑(n / 2).negOnePow := by sorry

-- @@v2-0357|Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map|tc-field-to-commring-domain
example : ∀ {R : Type u_1} [inst : CommRing R] {K : Type u_2} [inst_1 : CommRing K] [IsDomain K] [inst_2 : Algebra R K] [IsFractionRing R K]
  [IsIntegrallyClosed R] {p : Polynomial R}, p.Monic → (Irreducible p ↔ Irreducible (Polynomial.map (algebraMap R K) p)) := by sorry

-- @@v2-0361|Polynomial.aroots_pow|tc-isdomain-to-nozerodivisors
example : ∀ {S : Type v} {T : Type w} [inst : CommRing T] [inst_1 : CommRing S] [inst_2 : NoZeroDivisors S] [inst_3 : Algebra T S]
  (p : Polynomial T) (n : ℕ), (p ^ n).aroots S = n • p.aroots S := by sorry

-- @@v2-0363|Polynomial.X_sub_C_dvd_derivative_of_X_sub_C_dvd_divByMonic|tc-field-to-commring-domain
example : ∀ {K : Type u_1} [inst : CommRing K] [IsDomain K] (f : Polynomial K) {a : K},
  Polynomial.X - Polynomial.C a ∣ f /ₘ (Polynomial.X - Polynomial.C a) →
    Polynomial.X - Polynomial.C a ∣ Polynomial.derivative f := by sorry

-- @@v2-0364|Polynomial.X_sub_C_dvd_derivative_of_X_sub_C_dvd_divByMonic|tc-field-to-divisionring
example : ∀ {K : Type u_1} [inst : DivisionRing K] (f : Polynomial K) {a : K},
  Polynomial.X - Polynomial.C a ∣ f /ₘ (Polynomial.X - Polynomial.C a) →
    Polynomial.X - Polynomial.C a ∣ Polynomial.derivative f := by sorry

-- @@v2-0367|Polynomial.aroots_quadratic_eq_pair_iff_of_ne_zero|tc-isdomain-to-nozerodivisors
example : ∀ {T : Type u_2} {S : Type u_3} [inst : CommRing T] [inst_1 : CommRing S] [inst_2 : NoZeroDivisors S] [inst_3 : Algebra T S]
  {a b c : T} {x1 x2 : S},
  (algebraMap T S) a ≠ 0 →
    ((Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).aroots S = {x1, x2} ↔
      (algebraMap T S) b = -(algebraMap T S) a * (x1 + x2) ∧ (algebraMap T S) c = (algebraMap T S) a * x1 * x2) := by sorry

-- @@v2-0369|Polynomial.aroots_quadratic_eq_pair_iff_of_ne_zero'|tc-field-to-commring-domain
example : ∀ {T : Type u_2} {S : Type u_3} [inst : CommRing T] [inst_1 : CommRing S] [IsDomain S] [inst_2 : Algebra T S] {a b c : T} {x1 x2 : S},
  (algebraMap T S) a ≠ 0 →
    ((Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).aroots S = {x1, x2} ↔
      x1 + x2 = -(algebraMap T S) b / (algebraMap T S) a ∧ x1 * x2 = (algebraMap T S) c / (algebraMap T S) a) := by sorry

-- @@v2-0370|Polynomial.aroots_quadratic_eq_pair_iff_of_ne_zero'|tc-field-to-divisionring
example : ∀ {T : Type u_2} {S : Type u_3} [inst : CommRing T] [inst_1 : DivisionRing S] [inst_2 : Algebra T S] {a b c : T} {x1 x2 : S},
  (algebraMap T S) a ≠ 0 →
    ((Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).aroots S = {x1, x2} ↔
      x1 + x2 = -(algebraMap T S) b / (algebraMap T S) a ∧ x1 * x2 = (algebraMap T S) c / (algebraMap T S) a) := by sorry

-- @@v2-0373|Polynomial.aroots_smul_nonzero|tc-isdomain-to-nozerodivisors
example : ∀ {S : Type v} {T : Type w} [inst : CommRing T] [NoZeroDivisors T] [inst_2 : CommRing S] [inst_3 : IsDomain S]
  [inst_4 : Algebra T S] [Module.IsTorsionFree T S] {a : T} (p : Polynomial T), a ≠ 0 → (a • p).aroots S = p.aroots S := by sorry

-- @@v2-0375|Polynomial.associated_of_dvd_of_degree_eq|tc-field-to-commring-domain
example : ∀ {K : Type u_1} [inst : CommRing K] [IsDomain K] {p q : Polynomial K}, p ∣ q → p.degree = q.degree → Associated p q := by sorry

-- @@v2-0376|Polynomial.associated_of_dvd_of_degree_eq|tc-field-to-divisionring
example : ∀ {K : Type u_1} [inst : DivisionRing K] {p q : Polynomial K}, p ∣ q → p.degree = q.degree → Associated p q := by sorry

-- @@v2-0379|Polynomial.aroots_zero|tc-isdomain-to-nozerodivisors
example : ∀ {T : Type w} [inst : CommRing T] (S : Type u_1) [inst_1 : CommRing S] [inst_2 : NoZeroDivisors S] [inst_3 : Algebra T S],
  Polynomial.aroots 0 S = 0 := by sorry
