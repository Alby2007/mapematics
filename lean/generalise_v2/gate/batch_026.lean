import Mathlib

-- CANDIDATE v2-0390|Subgroup.le_normalizer_of_normal|tc-group-to-monoid
example : ∀ {G : Type u_1} [inst : Monoid G] {H K : Subgroup G} [H.Normal], K ≤ Subgroup.normalizer ↑H := by sorry

-- CANDIDATE v2-0391|Polynomial.bUnion_roots_finite|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u_1} {S : Type u_2} [inst : Semiring R] [inst_1 : CommRing S] [inst_2 : NoZeroDivisors S] [inst_3 : DecidableEq S]
  (m : R →+* S) (d : ℕ) {U : Set R},
  U.Finite → (⋃ f, ⋃ (_ : f.natDegree ≤ d ∧ ∀ (i : ℕ), f.coeff i ∈ U), ↑(Polynomial.map m f).roots.toFinset).Finite := by sorry

-- CANDIDATE v2-0392|Polynomial.Chebyshev.algebraMap_eval_C|tc-commring-to-ring
example : ∀ {R : Type u_1} {R' : Type u_2} [inst : Ring R] [inst_1 : CommRing R'] [inst_2 : Algebra R R'] (x : R) (n : ℤ),
  (algebraMap R R') (Polynomial.eval x (Polynomial.Chebyshev.C R n)) =
    Polynomial.eval ((algebraMap R R') x) (Polynomial.Chebyshev.C R' n) := by sorry

-- CANDIDATE v2-0393|Polynomial.coeff_mul_invOneSubPow_eq_hilbertPoly_eval|tc-field-to-commring-domain
example : ∀ {F : Type u_1} [inst : CommRing F] [CharZero F] {p : Polynomial F} (d : ℕ) {n : ℕ},
  p.natDegree < n →
    (PowerSeries.coeff n) (↑p * ↑(PowerSeries.invOneSubPow F d)) = Polynomial.eval (↑n) (p.hilbertPoly d) := by sorry

-- CANDIDATE v2-0394|Polynomial.coeff_mul_invOneSubPow_eq_hilbertPoly_eval|tc-field-to-divisionring
example : ∀ {F : Type u_1} [inst : DivisionRing F] [CharZero F] {p : Polynomial F} (d : ℕ) {n : ℕ},
  p.natDegree < n →
    (PowerSeries.coeff n) (↑p * ↑(PowerSeries.invOneSubPow F d)) = Polynomial.eval (↑n) (p.hilbertPoly d) := by sorry

-- CANDIDATE v2-0395|Subgroup.normal_iff_map_conj_eq|tc-group-to-divisionmonoid
example : ∀ {G : Type u_1} [inst : DivisionMonoid G] {H : Subgroup G}, H.Normal ↔ ∀ (g : G), Subgroup.map (↑(MulAut.conj g)) H = H := by sorry

-- CANDIDATE v2-0396|Subgroup.normal_iff_map_conj_eq|tc-group-to-monoid
example : ∀ {G : Type u_1} [inst : Monoid G] {H : Subgroup G}, H.Normal ↔ ∀ (g : G), Subgroup.map (↑(MulAut.conj g)) H = H := by sorry

-- CANDIDATE v2-0397|Polynomial.card_le_degree_of_subset_roots|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u} [inst : CommRing R] [inst_1 : NoZeroDivisors R] {p : Polynomial R} {Z : Finset R},
  Z.val ⊆ p.roots → Z.card ≤ p.natDegree := by sorry

-- CANDIDATE v2-0398|Polynomial.Chebyshev.algebraMap_eval_S|tc-commring-to-ring
example : ∀ {R : Type u_1} {R' : Type u_2} [inst : Ring R] [inst_1 : CommRing R'] [inst_2 : Algebra R R'] (x : R) (n : ℤ),
  (algebraMap R R') (Polynomial.eval x (Polynomial.Chebyshev.S R n)) =
    Polynomial.eval ((algebraMap R R') x) (Polynomial.Chebyshev.S R' n) := by sorry

-- CANDIDATE v2-0399|Polynomial.contraction_degree_eq_or_insep|tc-field-to-commring-domain
example : ∀ {F : Type u_1} [inst : CommRing F] (q : ℕ) [hq : NeZero q] [CharP F q] (g g' : Polynomial F) (m m' : ℕ),
  (Polynomial.expand F (q ^ m)) g = (Polynomial.expand F (q ^ m')) g' →
    g.Separable → g'.Separable → g.natDegree = g'.natDegree := by sorry

-- CANDIDATE v2-0400|Polynomial.contraction_degree_eq_or_insep|tc-field-to-divisionring
example : ∀ {F : Type u_1} [inst : DivisionRing F] (q : ℕ) [hq : NeZero q] [CharP F q] (g g' : Polynomial F) (m m' : ℕ),
  (Polynomial.expand F (q ^ m)) g = (Polynomial.expand F (q ^ m')) g' →
    g.Separable → g'.Separable → g.natDegree = g'.natDegree := by sorry

-- CANDIDATE v2-0401|Subgroup.normal_of_index_eq_two|tc-group-to-divisionmonoid
example : ∀ {G : Type u_1} [inst : DivisionMonoid G] {H : Subgroup G}, H.index = 2 → H.Normal := by sorry

-- CANDIDATE v2-0402|Subgroup.normal_of_index_eq_two|tc-group-to-monoid
example : ∀ {G : Type u_1} [inst : Monoid G] {H : Subgroup G}, H.index = 2 → H.Normal := by sorry

-- CANDIDATE v2-0403|Polynomial.card_roots'|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u} [inst : CommRing R] [inst_1 : NoZeroDivisors R] (p : Polynomial R), p.roots.card ≤ p.natDegree := by sorry

-- CANDIDATE v2-0404|Polynomial.Chebyshev.algebraMap_eval_T|tc-commring-to-ring
example : ∀ {R : Type u_1} {R' : Type u_2} [inst : Ring R] [inst_1 : CommRing R'] [inst_2 : Algebra R R'] (x : R) (n : ℤ),
  (algebraMap R R') (Polynomial.eval x (Polynomial.Chebyshev.T R n)) =
    Polynomial.eval ((algebraMap R R') x) (Polynomial.Chebyshev.T R' n) := by sorry
