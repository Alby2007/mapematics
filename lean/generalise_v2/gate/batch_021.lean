import Mathlib

-- CANDIDATE v2-0315|Polynomial.Chebyshev.iterate_derivative_U_eval_one_eq_div|tc-field-to-commring-domain
example : ∀ {𝔽 : Type u_3} [inst : CommRing 𝔽] [CharZero 𝔽] (n : ℤ) (k : ℕ),
  Polynomial.eval 1 ((⇑Polynomial.derivative)^[k] (Polynomial.Chebyshev.U 𝔽 n)) =
    ↑(∏ l ∈ Finset.range k, ((n + 1) ^ 2 - (↑l + 1) ^ 2)) * (↑n + 1) / ↑(∏ l ∈ Finset.range k, (2 * l + 3)) := by sorry

-- CANDIDATE v2-0316|Polynomial.Chebyshev.iterate_derivative_U_eval_one_eq_div|tc-field-to-divisionring
example : ∀ {𝔽 : Type u_3} [inst : DivisionRing 𝔽] [CharZero 𝔽] (n : ℤ) (k : ℕ),
  Polynomial.eval 1 ((⇑Polynomial.derivative)^[k] (Polynomial.Chebyshev.U 𝔽 n)) =
    ↑(∏ l ∈ Finset.range k, ((n + 1) ^ 2 - (↑l + 1) ^ 2)) * (↑n + 1) / ↑(∏ l ∈ Finset.range k, (2 * l + 3)) := by sorry

-- CANDIDATE v2-0317|Fintype.not_linearIndependent_iff|tc-group-to-divisionmonoid
example : ∀ {ι : Type u'} {R : Type u_2} {M : Type u_4} [inst : Ring R] [inst_1 : AddCommDivisionMonoid M] [inst_2 : _root_.Module R M]
  {v : ι → M} [inst_3 : Fintype ι], ¬LinearIndependent R v ↔ ∃ g, ∑ i, g i • v i = 0 ∧ ∃ i, g i ≠ 0 := by sorry

-- CANDIDATE v2-0318|Fintype.not_linearIndependent_iff|tc-group-to-monoid
example : ∀ {ι : Type u'} {R : Type u_2} {M : Type u_4} [inst : Ring R] [inst_1 : AddCommMonoid M] [inst_2 : _root_.Module R M]
  {v : ι → M} [inst_3 : Fintype ι], ¬LinearIndependent R v ↔ ∃ g, ∑ i, g i • v i = 0 ∧ ∃ i, g i ≠ 0 := by sorry

-- CANDIDATE v2-0319|Polynomial.aroots_X_pow|tc-isdomain-to-nozerodivisors
example : ∀ {S : Type v} {T : Type w} [inst : CommRing T] [inst_1 : CommRing S] [inst_2 : NoZeroDivisors S] [inst_3 : Algebra T S]
  (n : ℕ), (Polynomial.X ^ n).aroots S = n • {0} := by sorry

-- CANDIDATE v2-0320|Polynomial.Chebyshev.T_eval_zero_of_odd|tc-commring-to-ring
example : ∀ (R : Type u_1) [inst : Ring R] {n : ℤ}, Odd n → Polynomial.eval 0 (Polynomial.Chebyshev.T R n) = 0 := by sorry

-- CANDIDATE v2-0321|Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map|tc-field-to-commring-domain
example : ∀ {R : Type u_1} [inst : CommRing R] (K : Type u_2) [inst_1 : CommRing K] [inst_2 : Algebra R K] [IsFractionRing R K]
  [IsDomain R] [IsGCDMonoid R] {p q : Polynomial R},
  p.IsPrimitive → (p ∣ q ↔ Polynomial.map (algebraMap R K) p ∣ Polynomial.map (algebraMap R K) q) := by sorry

-- CANDIDATE v2-0322|Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map|tc-field-to-divisionring
example : ∀ {R : Type u_1} [inst : CommRing R] (K : Type u_2) [inst_1 : DivisionRing K] [inst_2 : Algebra R K] [IsFractionRing R K]
  [IsDomain R] [IsGCDMonoid R] {p q : Polynomial R},
  p.IsPrimitive → (p ∣ q ↔ Polynomial.map (algebraMap R K) p ∣ Polynomial.map (algebraMap R K) q) := by sorry

-- CANDIDATE v2-0323|FixedPoints.finrank_le_card|tc-group-to-divisionmonoid
example : ∀ (G : Type u) [inst : DivisionMonoid G] (F : Type v) [inst_1 : Field F] [inst_2 : MulSemiringAction G F] [inst_3 : Fintype G],
  Module.finrank (↥(FixedPoints.subfield G F)) F ≤ Fintype.card G := by sorry

-- CANDIDATE v2-0324|FixedPoints.finrank_le_card|tc-group-to-monoid
example : ∀ (G : Type u) [inst : Monoid G] (F : Type v) [inst_1 : Field F] [inst_2 : MulSemiringAction G F] [inst_3 : Fintype G],
  Module.finrank (↥(FixedPoints.subfield G F)) F ≤ Fintype.card G := by sorry

-- CANDIDATE v2-0325|Polynomial.aroots_X_sub_C|tc-isdomain-to-nozerodivisors
example : ∀ {S : Type v} {T : Type w} [inst : CommRing T] [inst_1 : CommRing S] [inst_2 : NoZeroDivisors S] [inst_3 : Algebra T S]
  (r : T), (Polynomial.X - Polynomial.C r).aroots S = {(algebraMap T S) r} := by sorry

-- CANDIDATE v2-0326|Polynomial.Chebyshev.U_eval_neg|tc-commring-to-ring
example : ∀ (R : Type u_1) [inst : Ring R] (n : ℕ) (x : R),
  Polynomial.eval (-x) (Polynomial.Chebyshev.U R ↑n) =
    ↑↑(↑n).negOnePow * Polynomial.eval x (Polynomial.Chebyshev.U R ↑n) := by sorry

-- CANDIDATE v2-0327|Polynomial.IsPrimitive.dvd_of_fraction_map_dvd_fraction_map|tc-field-to-commring-domain
example : ∀ {R : Type u_1} [inst : CommRing R] {K : Type u_2} [inst_1 : CommRing K] [inst_2 : Algebra R K] [IsFractionRing R K]
  [IsDomain R] [IsGCDMonoid R] {p q : Polynomial R},
  p.IsPrimitive → Polynomial.map (algebraMap R K) p ∣ Polynomial.map (algebraMap R K) q → p ∣ q := by sorry

-- CANDIDATE v2-0328|Polynomial.IsPrimitive.dvd_of_fraction_map_dvd_fraction_map|tc-field-to-divisionring
example : ∀ {R : Type u_1} [inst : CommRing R] {K : Type u_2} [inst_1 : DivisionRing K] [inst_2 : Algebra R K] [IsFractionRing R K]
  [IsDomain R] [IsGCDMonoid R] {p q : Polynomial R},
  p.IsPrimitive → Polynomial.map (algebraMap R K) p ∣ Polynomial.map (algebraMap R K) q → p ∣ q := by sorry

-- CANDIDATE v2-0329|Group.isCyclic_prod_iff|tc-group-to-divisionmonoid
example : ∀ {M : Type u_4} {N : Type u_5} [inst : DivisionMonoid M] [inst_1 : Group N],
  IsCyclic (M × N) ↔ IsCyclic M ∧ IsCyclic N ∧ (Nat.card M).Coprime (Nat.card N) := by sorry
