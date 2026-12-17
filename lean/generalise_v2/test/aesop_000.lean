import Mathlib

-- CANDIDATE v2-0212|Polynomial.Chebyshev.natDegree_U_natCast|tc-isdomain-to-nozerodivisors
example : ∀ (R : Type u_1) [inst : CommRing R] [NoZeroDivisors R] [NeZero 2] (n : ℕ), (Polynomial.Chebyshev.U R ↑n).natDegree = n := by
  aesop?

-- CANDIDATE v2-0032|Ideal.span_singleton_eq_span_singleton|tc-isdomain-to-nozerodivisors
example : ∀ {α : Type u} [inst : CommSemiring α] [NoZeroDivisors α] {x y : α}, Ideal.span {x} = Ideal.span {y} ↔ Associated x y := by
  aesop?

-- CANDIDATE v2-0285|Polynomial.Chebyshev.derivative_U_eval_one_dvd|tc-field-to-commring-domain
example : ∀ {𝔽 : Type u_3} [inst : CommRing 𝔽] (n : ℤ), 3 ∣ (↑n + 2) * (↑n + 1) * ↑n := by
  aesop?

-- CANDIDATE v2-0189|Irreducible.not_isRoot_of_natDegree_ne_one|tc-commring-to-ring
example : ∀ {R : Type u} [inst : Ring R] {p : Polynomial R} [IsDomain R],
  Irreducible p → p.natDegree ≠ 1 → ∀ {x : R}, ¬p.IsRoot x := by
  aesop?

-- CANDIDATE v2-0081|FiniteField.isSplittingField_of_card_eq|tc-field-to-commring-domain
example : ∀ (p : ℕ) [h_prime : Fact (Nat.Prime p)] (n : ℕ) {K : Type u_1} [inst : CommRing K] [inst_1 : Fintype K]
  [inst_2 : Algebra (ZMod p) K],
  Fintype.card K = p ^ n → Polynomial.IsSplittingField (ZMod p) K (Polynomial.X ^ p ^ n - Polynomial.X) := by
  aesop?

-- CANDIDATE v2-0238|minpoly.dvd|tc-field-to-commring-domain
example : ∀ (A : Type u_1) {B : Type u_2} [inst : CommRing A] [inst_1 : Ring B] [inst_2 : Algebra A B] (x : B) {p : Polynomial A},
  (Polynomial.aeval x) p = 0 → minpoly A x ∣ p := by
  aesop?

-- CANDIDATE v2-0136|IntermediateField.adjoin.finrank|tc-field-to-commring-domain
example : ∀ {K : Type u} [inst : CommRing K] {L : Type u_3} [inst_1 : Field L] [inst_2 : Algebra K L] {x : L},
  IsIntegral K x → Module.finrank K ↥K⟮x⟯ = (minpoly K x).natDegree := by
  aesop?

-- CANDIDATE v2-0021|Ideal.irreducible_iff_isMaximal_span_singleton|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u} [inst : CommSemiring R] [IsPrincipalIdealRing R] [NoZeroDivisors R] {p : R},
  p ≠ 0 → (Irreducible p ↔ Ideal.IsMaximal (R ∙ p)) := by
  aesop?

-- CANDIDATE v2-0319|Polynomial.aroots_X_pow|tc-isdomain-to-nozerodivisors
example : ∀ {S : Type v} {T : Type w} [inst : CommRing T] [inst_1 : CommRing S] [inst_2 : NoZeroDivisors S] [inst_3 : Algebra T S]
  (n : ℕ), (Polynomial.X ^ n).aroots S = n • {0} := by
  aesop?

-- CANDIDATE v2-0254|IsIntegrallyClosed.eq_map_mul_C_of_dvd|tc-field-to-commring-domain
example : ∀ {R : Type u_1} [inst : CommRing R] (K : Type u_2) [inst_1 : CommRing K] [inst_2 : Algebra R K] [IsFractionRing R K]
  [IsIntegrallyClosed R] {f : Polynomial R},
  f.Monic →
    ∀ {g : Polynomial K},
      g ∣ Polynomial.map (algebraMap R K) f → ∃ g', Polynomial.map (algebraMap R K) g' * Polynomial.C g.leadingCoeff = g := by
  aesop?
