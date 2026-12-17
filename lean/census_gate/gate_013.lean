import Mathlib

-- @@v2-0381|Polynomial.associated_of_dvd_of_natDegree_le|tc-field-to-commring-domain
example : ∀ {K : Type u_1} [inst : CommRing K] [IsDomain K] {p q : Polynomial K}, p ∣ q → q ≠ 0 → q.natDegree ≤ p.natDegree → Associated p q := by sorry

-- @@v2-0382|Polynomial.associated_of_dvd_of_natDegree_le|tc-field-to-divisionring
example : ∀ {K : Type u_1} [inst : DivisionRing K] {p q : Polynomial K}, p ∣ q → q ≠ 0 → q.natDegree ≤ p.natDegree → Associated p q := by sorry

-- @@v2-0385|Polynomial.associated_of_dvd_of_natDegree_le_of_leadingCoeff|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u} [inst : CommRing R] [NoZeroDivisors R] {p q : Polynomial R},
  p ∣ q → q.natDegree ≤ p.natDegree → q.leadingCoeff ∣ p.leadingCoeff → Associated p q := by sorry

-- @@v2-0387|Polynomial.coeff_eq_esymm_roots_of_splits|tc-field-to-commring-domain
example : ∀ {F : Type u_2} [inst : CommRing F] [IsDomain F] {p : Polynomial F},
  p.Splits →
    ∀ {k : ℕ}, k ≤ p.natDegree → p.coeff k = p.leadingCoeff * (-1) ^ (p.natDegree - k) * p.roots.esymm (p.natDegree - k) := by sorry

-- @@v2-0388|Polynomial.coeff_eq_esymm_roots_of_splits|tc-field-to-divisionring
example : ∀ {F : Type u_2} [inst : DivisionRing F] {p : Polynomial F},
  p.Splits →
    ∀ {k : ℕ}, k ≤ p.natDegree → p.coeff k = p.leadingCoeff * (-1) ^ (p.natDegree - k) * p.roots.esymm (p.natDegree - k) := by sorry

-- @@v2-0391|Polynomial.bUnion_roots_finite|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u_1} {S : Type u_2} [inst : Semiring R] [inst_1 : CommRing S] [inst_2 : NoZeroDivisors S] [inst_3 : DecidableEq S]
  (m : R →+* S) (d : ℕ) {U : Set R},
  U.Finite → (⋃ f, ⋃ (_ : f.natDegree ≤ d ∧ ∀ (i : ℕ), f.coeff i ∈ U), ↑(Polynomial.map m f).roots.toFinset).Finite := by sorry

-- @@v2-0393|Polynomial.coeff_mul_invOneSubPow_eq_hilbertPoly_eval|tc-field-to-commring-domain
example : ∀ {F : Type u_1} [inst : CommRing F] [IsDomain F] [CharZero F] {p : Polynomial F} (d : ℕ) {n : ℕ},
  p.natDegree < n →
    (PowerSeries.coeff n) (↑p * ↑(PowerSeries.invOneSubPow F d)) = Polynomial.eval (↑n) (p.hilbertPoly d) := by sorry

-- @@v2-0394|Polynomial.coeff_mul_invOneSubPow_eq_hilbertPoly_eval|tc-field-to-divisionring
example : ∀ {F : Type u_1} [inst : DivisionRing F] [CharZero F] {p : Polynomial F} (d : ℕ) {n : ℕ},
  p.natDegree < n →
    (PowerSeries.coeff n) (↑p * ↑(PowerSeries.invOneSubPow F d)) = Polynomial.eval (↑n) (p.hilbertPoly d) := by sorry

-- @@v2-0397|Polynomial.card_le_degree_of_subset_roots|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u} [inst : CommRing R] [inst_1 : NoZeroDivisors R] {p : Polynomial R} {Z : Finset R},
  Z.val ⊆ p.roots → Z.card ≤ p.natDegree := by sorry

-- @@v2-0399|Polynomial.contraction_degree_eq_or_insep|tc-field-to-commring-domain
example : ∀ {F : Type u_1} [inst : CommRing F] [IsDomain F] (q : ℕ) [hq : NeZero q] [CharP F q] (g g' : Polynomial F) (m m' : ℕ),
  (Polynomial.expand F (q ^ m)) g = (Polynomial.expand F (q ^ m')) g' →
    g.Separable → g'.Separable → g.natDegree = g'.natDegree := by sorry

-- @@v2-0400|Polynomial.contraction_degree_eq_or_insep|tc-field-to-divisionring
example : ∀ {F : Type u_1} [inst : DivisionRing F] (q : ℕ) [hq : NeZero q] [CharP F q] (g g' : Polynomial F) (m m' : ℕ),
  (Polynomial.expand F (q ^ m)) g = (Polynomial.expand F (q ^ m')) g' →
    g.Separable → g'.Separable → g.natDegree = g'.natDegree := by sorry

-- @@v2-0409|Polynomial.card_roots_X_pow_sub_C|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u} [inst : CommRing R] [inst_1 : NoZeroDivisors R] {n : ℕ},
  0 < n → ∀ (a : R), (Polynomial.X ^ n - Polynomial.C a).roots.card ≤ n := by sorry

-- @@v2-0413|card_alternatingGroup|tc-group-to-divisionmonoid
example : ∀ {α : Type u_1} [inst : Fintype α] [inst_1 : DecidableEq α] [Nontrivial α],
  Fintype.card ↥(alternatingDivisionMonoid α) = (Fintype.card α).factorial / 2 := by sorry

-- @@v2-0414|card_alternatingGroup|tc-group-to-monoid
example : ∀ {α : Type u_1} [inst : Fintype α] [inst_1 : DecidableEq α] [Nontrivial α],
  Fintype.card ↥(alternatingMonoid α) = (Fintype.card α).factorial / 2 := by sorry

-- @@v2-0415|Polynomial.card_roots_le_map|tc-isdomain-to-nozerodivisors
example : ∀ {A : Type u_1} {B : Type u_2} [inst : CommRing A] [inst_1 : CommRing B] [inst_2 : NoZeroDivisors A] [inst_3 : IsDomain B]
  {p : Polynomial A} {f : A →+* B}, Polynomial.map f p ≠ 0 → p.roots.card ≤ (Polynomial.map f p).roots.card := by sorry
