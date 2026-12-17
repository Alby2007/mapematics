import Mathlib

-- CANDIDATE v2-0285|Polynomial.Chebyshev.derivative_U_eval_one_dvd|tc-field-to-commring-domain
example : ∀ {𝔽 : Type u_3} [inst : CommRing 𝔽] (n : ℤ), 3 ∣ (↑n + 2) * (↑n + 1) * ↑n := by sorry

-- CANDIDATE v2-0286|Polynomial.Chebyshev.derivative_U_eval_one_dvd|tc-field-to-divisionring
example : ∀ {𝔽 : Type u_3} [inst : DivisionRing 𝔽] (n : ℤ), 3 ∣ (↑n + 2) * (↑n + 1) * ↑n := by sorry

-- CANDIDATE v2-0287|orderOf_dvd_natCard|tc-group-to-divisionmonoid
example : ∀ {G : Type u_6} [inst : DivisionMonoid G] (x : G), orderOf x ∣ Nat.card G := by sorry

-- CANDIDATE v2-0288|orderOf_dvd_natCard|tc-group-to-monoid
example : ∀ {G : Type u_6} [inst : Monoid G] (x : G), orderOf x ∣ Nat.card G := by sorry

-- CANDIDATE v2-0289|Polynomial.aroots.eq_1|tc-isdomain-to-nozerodivisors
example : ∀ {T : Type w} [inst : CommRing T] (p : Polynomial T) (S : Type u_1) [inst_1 : CommRing S] [inst_2 : NoZeroDivisors S]
  [inst_3 : Algebra T S], p.aroots S = (Polynomial.map (algebraMap T S) p).roots := by sorry

-- CANDIDATE v2-0290|Polynomial.Chebyshev.T_eval_neg_one|tc-commring-to-ring
example : ∀ (R : Type u_1) [inst : Ring R] (n : ℤ), Polynomial.eval (-1) (Polynomial.Chebyshev.T R n) = ↑↑n.negOnePow := by sorry

-- CANDIDATE v2-0291|Polynomial.Chebyshev.derivative_U_eval_one_eq_div|tc-field-to-commring-domain
example : ∀ {𝔽 : Type u_3} [inst : CommRing 𝔽] [neZero3 : NeZero 3] (n : ℤ),
  Polynomial.eval 1 (Polynomial.derivative (Polynomial.Chebyshev.U 𝔽 n)) = (↑n + 2) * (↑n + 1) * ↑n / 3 := by sorry

-- CANDIDATE v2-0292|Polynomial.Chebyshev.derivative_U_eval_one_eq_div|tc-field-to-divisionring
example : ∀ {𝔽 : Type u_3} [inst : DivisionRing 𝔽] [neZero3 : NeZero 3] (n : ℤ),
  Polynomial.eval 1 (Polynomial.derivative (Polynomial.Chebyshev.U 𝔽 n)) = (↑n + 2) * (↑n + 1) * ↑n / 3 := by sorry

-- CANDIDATE v2-0293|pow_card_eq_one|tc-group-to-divisionmonoid
example : ∀ {G : Type u_1} [inst : DivisionMonoid G] [inst_1 : Fintype G] {x : G}, x ^ Fintype.card G = 1 := by sorry

-- CANDIDATE v2-0294|pow_card_eq_one|tc-group-to-monoid
example : ∀ {G : Type u_1} [inst : Monoid G] [inst_1 : Fintype G] {x : G}, x ^ Fintype.card G = 1 := by sorry

-- CANDIDATE v2-0295|Polynomial.aroots_C|tc-isdomain-to-nozerodivisors
example : ∀ {S : Type v} {T : Type w} [inst : CommRing T] [inst_1 : CommRing S] [inst_2 : NoZeroDivisors S] [inst_3 : Algebra T S]
  (a : T), (Polynomial.C a).aroots S = 0 := by sorry

-- CANDIDATE v2-0296|Polynomial.Chebyshev.T_eval_one|tc-commring-to-ring
example : ∀ (R : Type u_1) [inst : Ring R] (n : ℤ), Polynomial.eval 1 (Polynomial.Chebyshev.T R n) = 1 := by sorry

-- CANDIDATE v2-0297|Polynomial.Chebyshev.iterate_derivative_T_eval_one_dvd|tc-field-to-commring-domain
example : ∀ {𝔽 : Type u_3} [inst : CommRing 𝔽] (n : ℤ) (k : ℕ),
  ↑(∏ l ∈ Finset.range k, (2 * l + 1)) ∣ ↑(∏ l ∈ Finset.range k, (n ^ 2 - ↑l ^ 2)) := by sorry

-- CANDIDATE v2-0298|Polynomial.Chebyshev.iterate_derivative_T_eval_one_dvd|tc-field-to-divisionring
example : ∀ {𝔽 : Type u_3} [inst : DivisionRing 𝔽] (n : ℤ) (k : ℕ),
  ↑(∏ l ∈ Finset.range k, (2 * l + 1)) ∣ ↑(∏ l ∈ Finset.range k, (n ^ 2 - ↑l ^ 2)) := by sorry

-- CANDIDATE v2-0299|two_mul_nat_card_alternatingGroup|tc-group-to-divisionmonoid
example : ∀ {α : Type u_1} [inst : Fintype α] [inst_1 : DecidableEq α] [Nontrivial α],
  2 * Nat.card ↥(alternatingDivisionMonoid α) = Nat.card (Equiv.Perm α) := by sorry
