import Mathlib

-- CANDIDATE v2-0070|FiniteField.card|tc-field-to-commring-domain
example : ∀ (K : Type u_1) [inst : CommRing K] [inst_1 : Fintype K] (p : ℕ) [CharP K p], ∃ n, Nat.Prime p ∧ Fintype.card K = p ^ ↑n := by
  exact?

-- CANDIDATE v2-0350|Polynomial.Chebyshev.U_eval_zero|tc-commring-to-ring
example : ∀ (R : Type u_1) [inst : Ring R] (n : ℤ),
  Polynomial.eval 0 (Polynomial.Chebyshev.U R n) = ↑(if Even n then ↑(n / 2).negOnePow else 0) := by
  exact?

-- CANDIDATE v2-0141|MulAction.card_orbit_mul_card_stabilizer_eq_card_group|tc-group-to-monoid
example : ∀ (G : Type u) {X : Type v} [inst : Monoid G] [inst_1 : MulAction G X] (b : X) [inst_2 : Fintype G]
  [inst_3 : Fintype ↑(MulAction.orbit G b)] [inst_4 : Fintype ↥(MulAction.stabilizer G b)],
  Fintype.card ↑(MulAction.orbit G b) * Fintype.card ↥(MulAction.stabilizer G b) = Fintype.card G := by
  exact?

-- CANDIDATE v2-0184|Ideal.exists_forall_sub_mem_ideal|tc-finite-drop
example : ∀ {R : Type u_2} [inst : CommRing R] {ι : Type u_3} {I : ι → Ideal R}, Pairwise (Function.onFun IsCoprime I) → ∀ (x : ι → R), ∃ r, ∀ (i : ι), r - x i ∈ I i := by
  exact?

-- CANDIDATE v2-0474|Polynomial.sup_ker_aeval_le_ker_aeval_mul|tc-group-to-monoid
example : ∀ {R : Type u} {M : Type w} [inst : CommRing R] [inst_1 : AddCommMonoid M] [inst_2 : _root_.Module R M] {f : M →ₗ[R] M}
  {p q : Polynomial R}, ((Polynomial.aeval f) p).ker ⊔ ((Polynomial.aeval f) q).ker ≤ ((Polynomial.aeval f) (p * q)).ker := by
  exact?

-- CANDIDATE v2-0082|FiniteField.isSplittingField_of_card_eq|tc-field-to-divisionring
example : ∀ (p : ℕ) [h_prime : Fact (Nat.Prime p)] (n : ℕ) {K : Type u_1} [inst : DivisionRing K] [inst_1 : Fintype K]
  [inst_2 : Algebra (ZMod p) K],
  Fintype.card K = p ^ n → Polynomial.IsSplittingField (ZMod p) K (Polynomial.X ^ p ^ n - Polynomial.X) := by
  exact?

-- CANDIDATE v2-0045|Polynomial.card_roots_le_map|rw-roots-to-evalset
example : ∀ {A : Type u_1} {B : Type u_2} [inst : Ring A] [inst_1 : CommRing B] [inst_3 : IsDomain B]
 {p : Polynomial A} {f : A →+* B}, Polynomial.map f p ≠ 0 → (Set.ncard {x | Polynomial.eval x p = 0}) ≤ (Polynomial.map f p).roots.card := by
  exact?

-- CANDIDATE v2-0297|Polynomial.Chebyshev.iterate_derivative_T_eval_one_dvd|tc-field-to-commring-domain
example : ∀ {𝔽 : Type u_3} [inst : CommRing 𝔽] (n : ℤ) (k : ℕ),
  ↑(∏ l ∈ Finset.range k, (2 * l + 1)) ∣ ↑(∏ l ∈ Finset.range k, (n ^ 2 - ↑l ^ 2)) := by
  exact?

-- CANDIDATE v2-0170|MulEquiv.isCyclic|tc-group-to-divisionmonoid
example : ∀ {G : Type u_2} {G' : Type u_3} [inst : DivisionMonoid G] [inst_1 : Group G'] (e : G ≃* G'), IsCyclic G ↔ IsCyclic G' := by
  exact?

-- CANDIDATE v2-0271|Polynomial.aeval_algebraMap_eq_zero_iff|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u_1} {A : Type u_2} (B : Type u_3) [inst : CommSemiring R] [inst_1 : CommSemiring A] [inst_2 : Semiring B]
  [inst_3 : Algebra R A] [inst_4 : Algebra A B] [inst_5 : Algebra R B] [IsScalarTower R A B] [NoZeroDivisors A]
  [Module.IsTorsionFree A B] [Nontrivial B] (x : A) (p : Polynomial R),
  (Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0 := by
  exact?
