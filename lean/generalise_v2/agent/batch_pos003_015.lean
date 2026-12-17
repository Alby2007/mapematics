import Mathlib

-- position 3: v2-0189|Irreducible.not_isRoot_of_natDegree_ne_one|tc-commring-to-ring
example : ∀ {R : Type u} [inst : Ring R] {p : Polynomial R} [IsDomain R],
  Irreducible p → p.natDegree ≠ 1 → ∀ {x : R}, ¬p.IsRoot x := by
  exact?

-- position 4: v2-0081|FiniteField.isSplittingField_of_card_eq|tc-field-to-commring-domain
example : ∀ (p : ℕ) [h_prime : Fact (Nat.Prime p)] (n : ℕ) {K : Type u_1} [inst : CommRing K] [inst_1 : Fintype K]
  [inst_2 : Algebra (ZMod p) K],
  Fintype.card K = p ^ n → Polynomial.IsSplittingField (ZMod p) K (Polynomial.X ^ p ^ n - Polynomial.X) := by
  exact?

-- position 5: v2-0238|minpoly.dvd|tc-field-to-commring-domain
example : ∀ (A : Type u_1) {B : Type u_2} [inst : CommRing A] [inst_1 : Ring B] [inst_2 : Algebra A B] (x : B) {p : Polynomial A},
  (Polynomial.aeval x) p = 0 → minpoly A x ∣ p := by
  exact?

-- position 6: v2-0136|IntermediateField.adjoin.finrank|tc-field-to-commring-domain
example : ∀ {K : Type u} [inst : CommRing K] {L : Type u_3} [inst_1 : Field L] [inst_2 : Algebra K L] {x : L},
  IsIntegral K x → Module.finrank K ↥K⟮x⟯ = (minpoly K x).natDegree := by
  exact?

-- position 7: v2-0021|Ideal.irreducible_iff_isMaximal_span_singleton|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u} [inst : CommSemiring R] [IsPrincipalIdealRing R] [NoZeroDivisors R] {p : R},
  p ≠ 0 → (Irreducible p ↔ Ideal.IsMaximal (R ∙ p)) := by
  exact?

-- position 8: v2-0319|Polynomial.aroots_X_pow|tc-isdomain-to-nozerodivisors
example : ∀ {S : Type v} {T : Type w} [inst : CommRing T] [inst_1 : CommRing S] [inst_2 : NoZeroDivisors S] [inst_3 : Algebra T S]
  (n : ℕ), (Polynomial.X ^ n).aroots S = n • {0} := by
  exact?

-- position 9: v2-0254|IsIntegrallyClosed.eq_map_mul_C_of_dvd|tc-field-to-commring-domain
example : ∀ {R : Type u_1} [inst : CommRing R] (K : Type u_2) [inst_1 : CommRing K] [inst_2 : Algebra R K] [IsFractionRing R K]
  [IsIntegrallyClosed R] {f : Polynomial R},
  f.Monic →
    ∀ {g : Polynomial K},
      g ∣ Polynomial.map (algebraMap R K) f → ∃ g', Polynomial.map (algebraMap R K) g' * Polynomial.C g.leadingCoeff = g := by
  exact?

-- position 10: v2-0263|exists_prime_orderOf_dvd_card|tc-group-to-divisionmonoid
example : ∀ {G : Type u_3} [inst : DivisionMonoid G] [inst_1 : Fintype G] (p : ℕ) [hp : Fact (Nat.Prime p)],
  p ∣ Fintype.card G → ∃ x, orderOf x = p := by
  exact?

-- position 11: v2-0012|Polynomial.Monic.roots_map_of_card_eq_natDegree|rw-roots-to-evalset
example : ∀ {A : Type u_1} {B : Type u_2} [inst : Ring A] [inst_1 : CommRing B] [inst_3 : IsDomain B]
 {p : Polynomial A},
 p.Monic → ∀ (f : A →+* B), (Set.ncard {x | Polynomial.eval x p = 0}) = p.natDegree → Multiset.map (⇑f) p.roots = (Polynomial.map f p).roots := by
  exact?

-- position 12: v2-0415|Polynomial.card_roots_le_map|tc-isdomain-to-nozerodivisors
example : ∀ {A : Type u_1} {B : Type u_2} [inst : CommRing A] [inst_1 : CommRing B] [inst_2 : NoZeroDivisors A] [inst_3 : IsDomain B]
  {p : Polynomial A} {f : A →+* B}, Polynomial.map f p ≠ 0 → p.roots.card ≤ (Polynomial.map f p).roots.card := by
  exact?

-- position 13: v2-0303|Polynomial.Chebyshev.iterate_derivative_T_eval_one_eq_div|tc-field-to-commring-domain
example : ∀ {𝔽 : Type u_3} [inst : CommRing 𝔽] [CharZero 𝔽] (n : ℤ) (k : ℕ),
  Polynomial.eval 1 ((⇑Polynomial.derivative)^[k] (Polynomial.Chebyshev.T 𝔽 n)) =
    ↑(∏ l ∈ Finset.range k, (n ^ 2 - ↑l ^ 2)) / ↑(∏ l ∈ Finset.range k, (2 * l + 1)) := by
  exact?

-- position 14: v2-0228|Polynomial.IsPrimitive.dvd_of_fraction_map_dvd_fraction_map|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u_1} [inst : CommRing R] {K : Type u_2} [inst_1 : Field K] [inst_2 : Algebra R K] [IsFractionRing R K]
  [NoZeroDivisors R] [IsGCDMonoid R] {p q : Polynomial R},
  p.IsPrimitive → Polynomial.map (algebraMap R K) p ∣ Polynomial.map (algebraMap R K) q → p ∣ q := by
  exact?

-- position 15: v2-0381|Polynomial.associated_of_dvd_of_natDegree_le|tc-field-to-commring-domain
example : ∀ {K : Type u_1} [inst : CommRing K] {p q : Polynomial K}, p ∣ q → q ≠ 0 → q.natDegree ≤ p.natDegree → Associated p q := by
  exact?
