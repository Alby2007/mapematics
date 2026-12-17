import Mathlib

-- CANDIDATE v2-0375|Polynomial.associated_of_dvd_of_degree_eq|tc-field-to-commring-domain
example : ∀ {K : Type u_1} [inst : CommRing K] {p q : Polynomial K}, p ∣ q → p.degree = q.degree → Associated p q := by sorry

-- CANDIDATE v2-0376|Polynomial.associated_of_dvd_of_degree_eq|tc-field-to-divisionring
example : ∀ {K : Type u_1} [inst : DivisionRing K] {p q : Polynomial K}, p ∣ q → p.degree = q.degree → Associated p q := by sorry

-- CANDIDATE v2-0377|Subgroup.closure_union|tc-group-to-divisionmonoid
example : ∀ {G : Type u_1} [inst : DivisionMonoid G] (s t : Set G), Subgroup.closure (s ∪ t) = Subgroup.closure s ⊔ Subgroup.closure t := by sorry

-- CANDIDATE v2-0378|Subgroup.closure_union|tc-group-to-monoid
example : ∀ {G : Type u_1} [inst : Monoid G] (s t : Set G), Subgroup.closure (s ∪ t) = Subgroup.closure s ⊔ Subgroup.closure t := by sorry

-- CANDIDATE v2-0379|Polynomial.aroots_zero|tc-isdomain-to-nozerodivisors
example : ∀ {T : Type w} [inst : CommRing T] (S : Type u_1) [inst_1 : CommRing S] [inst_2 : NoZeroDivisors S] [inst_3 : Algebra T S],
  Polynomial.aroots 0 S = 0 := by sorry

-- CANDIDATE v2-0380|Polynomial.Chebyshev.aeval_T|tc-commring-to-ring
example : ∀ {R : Type u_1} {R' : Type u_2} [inst : Ring R] [inst_1 : CommRing R'] [inst_2 : Algebra R R'] (x : R') (n : ℤ),
  (Polynomial.aeval x) (Polynomial.Chebyshev.T R n) = Polynomial.eval x (Polynomial.Chebyshev.T R' n) := by sorry

-- CANDIDATE v2-0381|Polynomial.associated_of_dvd_of_natDegree_le|tc-field-to-commring-domain
example : ∀ {K : Type u_1} [inst : CommRing K] {p q : Polynomial K}, p ∣ q → q ≠ 0 → q.natDegree ≤ p.natDegree → Associated p q := by sorry

-- CANDIDATE v2-0382|Polynomial.associated_of_dvd_of_natDegree_le|tc-field-to-divisionring
example : ∀ {K : Type u_1} [inst : DivisionRing K] {p q : Polynomial K}, p ∣ q → q ≠ 0 → q.natDegree ≤ p.natDegree → Associated p q := by sorry

-- CANDIDATE v2-0383|Subgroup.coe_inf|tc-group-to-divisionmonoid
example : ∀ {G : Type u_1} [inst : DivisionMonoid G] (p p' : Subgroup G), ↑(p ⊓ p') = ↑p ∩ ↑p' := by sorry

-- CANDIDATE v2-0384|Subgroup.coe_inf|tc-group-to-monoid
example : ∀ {G : Type u_1} [inst : Monoid G] (p p' : Subgroup G), ↑(p ⊓ p') = ↑p ∩ ↑p' := by sorry

-- CANDIDATE v2-0385|Polynomial.associated_of_dvd_of_natDegree_le_of_leadingCoeff|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u} [inst : CommRing R] [NoZeroDivisors R] {p q : Polynomial R},
  p ∣ q → q.natDegree ≤ p.natDegree → q.leadingCoeff ∣ p.leadingCoeff → Associated p q := by sorry

-- CANDIDATE v2-0386|Polynomial.Chebyshev.aeval_U|tc-commring-to-ring
example : ∀ {R : Type u_1} {R' : Type u_2} [inst : Ring R] [inst_1 : CommRing R'] [inst_2 : Algebra R R'] (x : R') (n : ℤ),
  (Polynomial.aeval x) (Polynomial.Chebyshev.U R n) = Polynomial.eval x (Polynomial.Chebyshev.U R' n) := by sorry

-- CANDIDATE v2-0387|Polynomial.coeff_eq_esymm_roots_of_splits|tc-field-to-commring-domain
example : ∀ {F : Type u_2} [inst : CommRing F] {p : Polynomial F},
  p.Splits →
    ∀ {k : ℕ}, k ≤ p.natDegree → p.coeff k = p.leadingCoeff * (-1) ^ (p.natDegree - k) * p.roots.esymm (p.natDegree - k) := by sorry

-- CANDIDATE v2-0388|Polynomial.coeff_eq_esymm_roots_of_splits|tc-field-to-divisionring
example : ∀ {F : Type u_2} [inst : DivisionRing F] {p : Polynomial F},
  p.Splits →
    ∀ {k : ℕ}, k ≤ p.natDegree → p.coeff k = p.leadingCoeff * (-1) ^ (p.natDegree - k) * p.roots.esymm (p.natDegree - k) := by sorry

-- CANDIDATE v2-0389|Subgroup.le_normalizer_of_normal|tc-group-to-divisionmonoid
example : ∀ {G : Type u_1} [inst : DivisionMonoid G] {H K : Subgroup G} [H.Normal], K ≤ Subgroup.normalizer ↑H := by sorry
