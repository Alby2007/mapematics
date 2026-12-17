import Mathlib

-- CANDIDATE v2-0263|exists_prime_orderOf_dvd_card|tc-group-to-divisionmonoid
example : ∀ {G : Type u_3} [inst : DivisionMonoid G] [inst_1 : Fintype G] (p : ℕ) [hp : Fact (Nat.Prime p)],
  p ∣ Fintype.card G → ∃ x, orderOf x = p := by
  exact?

-- CANDIDATE v2-0012|Polynomial.Monic.roots_map_of_card_eq_natDegree|rw-roots-to-evalset
example : ∀ {A : Type u_1} {B : Type u_2} [inst : Ring A] [inst_1 : CommRing B] [inst_3 : IsDomain B]
 {p : Polynomial A},
 p.Monic → ∀ (f : A →+* B), (Set.ncard {x | Polynomial.eval x p = 0}) = p.natDegree → Multiset.map (⇑f) p.roots = (Polynomial.map f p).roots := by
  exact?

-- CANDIDATE v2-0415|Polynomial.card_roots_le_map|tc-isdomain-to-nozerodivisors
example : ∀ {A : Type u_1} {B : Type u_2} [inst : CommRing A] [inst_1 : CommRing B] [inst_2 : NoZeroDivisors A] [inst_3 : IsDomain B]
  {p : Polynomial A} {f : A →+* B}, Polynomial.map f p ≠ 0 → p.roots.card ≤ (Polynomial.map f p).roots.card := by
  exact?

-- CANDIDATE v2-0303|Polynomial.Chebyshev.iterate_derivative_T_eval_one_eq_div|tc-field-to-commring-domain
example : ∀ {𝔽 : Type u_3} [inst : CommRing 𝔽] [CharZero 𝔽] (n : ℤ) (k : ℕ),
  Polynomial.eval 1 ((⇑Polynomial.derivative)^[k] (Polynomial.Chebyshev.T 𝔽 n)) =
    ↑(∏ l ∈ Finset.range k, (n ^ 2 - ↑l ^ 2)) / ↑(∏ l ∈ Finset.range k, (2 * l + 1)) := by
  exact?

-- CANDIDATE v2-0228|Polynomial.IsPrimitive.dvd_of_fraction_map_dvd_fraction_map|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u_1} [inst : CommRing R] {K : Type u_2} [inst_1 : Field K] [inst_2 : Algebra R K] [IsFractionRing R K]
  [NoZeroDivisors R] [IsGCDMonoid R] {p q : Polynomial R},
  p.IsPrimitive → Polynomial.map (algebraMap R K) p ∣ Polynomial.map (algebraMap R K) q → p ∣ q := by
  exact?

-- CANDIDATE v2-0381|Polynomial.associated_of_dvd_of_natDegree_le|tc-field-to-commring-domain
example : ∀ {K : Type u_1} [inst : CommRing K] {p q : Polynomial K}, p ∣ q → q ≠ 0 → q.natDegree ≤ p.natDegree → Associated p q := by
  exact?

-- CANDIDATE v2-0015|Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map|tc-field-to-commring-domain
example : ∀ {R : Type u_1} [inst : CommRing R] {K : Type u_2} [inst_1 : CommRing K] [inst_2 : Algebra R K] [IsFractionRing R K]
  [IsDomain R] [IsGCDMonoid R] {p : Polynomial R},
  p.IsPrimitive → (Irreducible p ↔ Irreducible (Polynomial.map (algebraMap R K) p)) := by
  exact?

-- CANDIDATE v2-0387|Polynomial.coeff_eq_esymm_roots_of_splits|tc-field-to-commring-domain
example : ∀ {F : Type u_2} [inst : CommRing F] {p : Polynomial F},
  p.Splits →
    ∀ {k : ℕ}, k ≤ p.natDegree → p.coeff k = p.leadingCoeff * (-1) ^ (p.natDegree - k) * p.roots.esymm (p.natDegree - k) := by
  exact?

-- CANDIDATE v2-0462|Polynomial.sup_aeval_range_eq_top_of_isCoprime|tc-group-to-monoid
example : ∀ {R : Type u} {M : Type w} [inst : CommRing R] [inst_1 : AddCommMonoid M] [inst_2 : _root_.Module R M] (f : M →ₗ[R] M)
  {p q : Polynomial R}, IsCoprime p q → ((Polynomial.aeval f) p).range ⊔ ((Polynomial.aeval f) q).range = ⊤ := by
  exact?

-- CANDIDATE v2-0047|Polynomial.X_sub_C_dvd_sub_C_eval|tc-commring-to-ring
example : ∀ {R : Type u} {a : R} [inst : Ring R] {p : Polynomial R},
  Polynomial.X - Polynomial.C a ∣ p - Polynomial.C (Polynomial.eval a p) := by
  exact?
