import Mathlib

-- CANDIDATE v2-0204|Polynomial.Chebyshev.natDegree_U|tc-isdomain-to-nozerodivisors
example : ∀ (R : Type u_1) [inst : CommRing R] [NoZeroDivisors R] [NeZero 2] (n : ℤ),
  (Polynomial.Chebyshev.U R n).natDegree = (n + 1).natAbs - 1 := by
  aesop?

-- CANDIDATE v2-0024|CommGroup.equiv_free_prod_prod_multiplicative_zmod|tc-commgroup-to-group
example : ∀ (G : Type u_1) [inst : Group G] [hG : Group.FG G],
  ∃ ι j x x p,
    ∃ (_ : ∀ (i : ι), Nat.Prime (p i)),
      ∃ e, Nonempty (G ≃* (j → Multiplicative ℤ) × ((i : ι) → Multiplicative (ZMod (p i ^ e i)))) := by
  aesop?

-- CANDIDATE v2-0382|Polynomial.associated_of_dvd_of_natDegree_le|tc-field-to-divisionring
example : ∀ {K : Type u_1} [inst : DivisionRing K] {p q : Polynomial K}, p ∣ q → q ≠ 0 → q.natDegree ≤ p.natDegree → Associated p q := by
  aesop?

-- CANDIDATE v2-0104|FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic|tc-field-to-divisionring
example : ∀ (K : Type u_1) [inst : DivisionRing K] [inst_1 : Fintype K] (L : Type u_3) [inst_2 : Field L] [inst_3 : Algebra K L]
  [inst_4 : Finite L], orderOf (FiniteField.frobeniusAlgEquivOfAlgebraic K L) = Module.finrank K L := by
  aesop?

-- CANDIDATE v2-0074|IsPGroup.center_nontrivial|tc-group-to-divisionmonoid
example : ∀ {p : ℕ} {G : Type u_1} [inst : DivisionMonoid G],
  IsPGroup p G → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial G] [Finite G], Nontrivial ↥(Subgroup.center G) := by
  aesop?

-- CANDIDATE v2-0464|Polynomial.Chebyshev.iterate_derivative_T_eval_zero_recurrence|tc-commring-to-ring
example : ∀ {R : Type u_1} [inst : Ring R] (n : ℤ) (k : ℕ),
  Polynomial.eval 0 ((⇑Polynomial.derivative)^[k + 2] (Polynomial.Chebyshev.T R n)) =
    -(↑n ^ 2 - ↑k ^ 2) * Polynomial.eval 0 ((⇑Polynomial.derivative)^[k] (Polynomial.Chebyshev.T R n)) := by
  aesop?

-- CANDIDATE v2-0061|orderOf_pow|tc-finite-drop
example : ∀ {G : Type u_1} [inst : LeftCancelMonoid G] {n : ℕ} (x : G), orderOf (x ^ n) = orderOf x / (orderOf x).gcd n := by
  aesop?

-- CANDIDATE v2-0172|Polynomial.Chebyshev.degree_T|tc-isdomain-to-nozerodivisors
example : ∀ (R : Type u_1) [inst : CommRing R] [NoZeroDivisors R] [NeZero 2] (n : ℤ), (Polynomial.Chebyshev.T R n).degree = ↑n.natAbs := by
  aesop?

-- CANDIDATE v2-0222|isSolvable_gal_minpoly|tc-field-to-commring-domain
example : ∀ {F : Type u_1} {E : Type u_2} [inst : CommRing F] [inst_1 : Field E] [inst_2 : Algebra F E] {x : E},
  x ∈ solvableByRad F E → Group.IsSolvable (minpoly F x).Gal := by
  aesop?

-- CANDIDATE v2-0196|Polynomial.Chebyshev.natDegree_T|tc-isdomain-to-nozerodivisors
example : ∀ (R : Type u_1) [inst : CommRing R] [NoZeroDivisors R] [NeZero 2] (n : ℤ), (Polynomial.Chebyshev.T R n).natDegree = n.natAbs := by
  aesop?
