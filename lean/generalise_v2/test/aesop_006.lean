import Mathlib

-- CANDIDATE v2-0108|IsPGroup.isMulCommutative_of_card_eq_prime_sq|tc-group-to-monoid
example : ∀ {p : ℕ} {G : Type u_1} [inst : Monoid G] [Fact (Nat.Prime p)], Nat.card G = p ^ 2 → IsMulCommutative G := by
  aesop?

-- CANDIDATE v2-0234|Sylow.exists_subgroup_card_pow_prime|tc-group-to-divisionmonoid
example : ∀ {G : Type u} [inst : DivisionMonoid G] [Finite G] (p : ℕ) {n : ℕ} [Fact (Nat.Prime p)],
  p ^ n ∣ Nat.card G → ∃ K, Nat.card ↥K = p ^ n := by
  aesop?

-- CANDIDATE v2-0248|Submodule.finite_quotient_smul|tc-finite-drop
example : ∀ {R : Type u_1} {M : Type u_2} [inst : CommRing R] [inst_1 : AddCommGroup M] [inst_2 : _root_.Module R M] (I : Ideal R) {N : Submodule R M} [Finite (M ⧸ N)], N.FG → Finite (M ⧸ I • N) := by
  aesop?

-- CANDIDATE v2-0026|den_dvd_of_is_root|tc-field-to-commring-domain
example : ∀ {A : Type u_1} {K : Type u_2} [inst : CommRing A] [inst_1 : IsDomain A] [inst_2 : UniqueFactorizationMonoid A]
  [inst_3 : CommRing K] [inst_4 : Algebra A K] [inst_5 : IsFractionRing A K] {p : Polynomial A} {r : K},
  (Polynomial.aeval r) p = 0 → ↑(IsFractionRing.den A r) ∣ p.leadingCoeff := by
  aesop?

-- CANDIDATE v2-0457|Polynomial.coeff_eq_esymm_roots_of_card|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u_1} [inst : CommRing R] [inst_1 : NoZeroDivisors R] {p : Polynomial R},
  p.roots.card = p.natDegree →
    ∀ {k : ℕ}, k ≤ p.natDegree → p.coeff k = p.leadingCoeff * (-1) ^ (p.natDegree - k) * p.roots.esymm (p.natDegree - k) := by
  aesop?

-- CANDIDATE v2-0363|Polynomial.X_sub_C_dvd_derivative_of_X_sub_C_dvd_divByMonic|tc-field-to-commring-domain
example : ∀ {K : Type u_1} [inst : CommRing K] (f : Polynomial K) {a : K},
  Polynomial.X - Polynomial.C a ∣ f /ₘ (Polynomial.X - Polynomial.C a) →
    Polynomial.X - Polynomial.C a ∣ Polynomial.derivative f := by
  aesop?

-- CANDIDATE v2-0161|MulAction.toPerm_injective|tc-group-to-monoid
example : ∀ {α : Type u_5} {β : Type u_6} [inst : Monoid α] [inst_1 : MulAction α β] [FaithfulSMul α β],
  Function.Injective MulAction.toPerm := by
  aesop?

-- CANDIDATE v2-0267|IsPrimitiveRoot.minpoly_eq_cyclotomic_of_irreducible|tc-field-to-commring-domain
example : ∀ {K : Type u_2} [inst : CommRing K] {R : Type u_3} [inst_1 : CommRing R] [IsDomain R] {μ : R} {n : ℕ}
  [inst_3 : Algebra K R],
  IsPrimitiveRoot μ n → Irreducible (Polynomial.cyclotomic n K) → ∀ [NeZero ↑n], Polynomial.cyclotomic n K = minpoly K μ := by
  aesop?

-- CANDIDATE v2-0351|Polynomial.Monic.dvd_of_fraction_map_dvd_fraction_map|tc-field-to-commring-domain
example : ∀ {R : Type u_1} [inst : CommRing R] {K : Type u_2} [inst_1 : CommRing K] [inst_2 : Algebra R K] [IsFractionRing R K]
  [IsIntegrallyClosed R] {p q : Polynomial R},
  p.Monic → q.Monic → Polynomial.map (algebraMap R K) q ∣ Polynomial.map (algebraMap R K) p → q ∣ p := by
  aesop?

-- CANDIDATE v2-0034|Polynomial.card_roots_X_pow_sub_C|rw-roots-to-evalset
example : ∀ {R : Type u} [inst : Ring R] {n : ℕ},
 0 < n → ∀ (a : R), (Polynomial.X ^ n - Polynomial.C a).roots.card ≤ n := by
  aesop?
