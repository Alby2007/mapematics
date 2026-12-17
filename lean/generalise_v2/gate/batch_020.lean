import Mathlib

-- CANDIDATE v2-0300|two_mul_nat_card_alternatingGroup|tc-group-to-monoid
example : ∀ {α : Type u_1} [inst : Fintype α] [inst_1 : DecidableEq α] [Nontrivial α],
  2 * Nat.card ↥(alternatingMonoid α) = Nat.card (Equiv.Perm α) := by sorry

-- CANDIDATE v2-0301|Polynomial.aroots_C_mul|tc-isdomain-to-nozerodivisors
example : ∀ {S : Type v} {T : Type w} [inst : CommRing T] [NoZeroDivisors T] [inst_2 : CommRing S] [inst_3 : IsDomain S]
  [inst_4 : Algebra T S] [Module.IsTorsionFree T S] {a : T} (p : Polynomial T),
  a ≠ 0 → (Polynomial.C a * p).aroots S = p.aroots S := by sorry

-- CANDIDATE v2-0302|Polynomial.Chebyshev.T_eval_two_mul_zero|tc-commring-to-ring
example : ∀ (R : Type u_1) [inst : Ring R] (n : ℤ), Polynomial.eval 0 (Polynomial.Chebyshev.T R (2 * n)) = ↑↑n.negOnePow := by sorry

-- CANDIDATE v2-0303|Polynomial.Chebyshev.iterate_derivative_T_eval_one_eq_div|tc-field-to-commring-domain
example : ∀ {𝔽 : Type u_3} [inst : CommRing 𝔽] [CharZero 𝔽] (n : ℤ) (k : ℕ),
  Polynomial.eval 1 ((⇑Polynomial.derivative)^[k] (Polynomial.Chebyshev.T 𝔽 n)) =
    ↑(∏ l ∈ Finset.range k, (n ^ 2 - ↑l ^ 2)) / ↑(∏ l ∈ Finset.range k, (2 * l + 1)) := by sorry

-- CANDIDATE v2-0304|Polynomial.Chebyshev.iterate_derivative_T_eval_one_eq_div|tc-field-to-divisionring
example : ∀ {𝔽 : Type u_3} [inst : DivisionRing 𝔽] [CharZero 𝔽] (n : ℤ) (k : ℕ),
  Polynomial.eval 1 ((⇑Polynomial.derivative)^[k] (Polynomial.Chebyshev.T 𝔽 n)) =
    ↑(∏ l ∈ Finset.range k, (n ^ 2 - ↑l ^ 2)) / ↑(∏ l ∈ Finset.range k, (2 * l + 1)) := by sorry

-- CANDIDATE v2-0305|zpow_add|tc-group-to-divisionmonoid
example : ∀ {G : Type u_3} [inst : DivisionMonoid G] (a : G) (m n : ℤ), a ^ (m + n) = a ^ m * a ^ n := by sorry

-- CANDIDATE v2-0306|zpow_add|tc-group-to-monoid
example : ∀ {G : Type u_3} [inst : Monoid G] (a : G) (m n : ℤ), a ^ (m + n) = a ^ m * a ^ n := by sorry

-- CANDIDATE v2-0307|Polynomial.aroots_C_mul_X_pow|tc-isdomain-to-nozerodivisors
example : ∀ {S : Type v} {T : Type w} [inst : CommRing T] [NoZeroDivisors T] [inst_2 : CommRing S] [inst_3 : IsDomain S]
  [inst_4 : Algebra T S] [Module.IsTorsionFree T S] {a : T},
  a ≠ 0 → ∀ (n : ℕ), (Polynomial.C a * Polynomial.X ^ n).aroots S = n • {0} := by sorry

-- CANDIDATE v2-0308|Polynomial.Chebyshev.T_eval_zero|tc-commring-to-ring
example : ∀ (R : Type u_1) [inst : Ring R] (n : ℤ),
  Polynomial.eval 0 (Polynomial.Chebyshev.T R n) = ↑(if Even n then ↑(n / 2).negOnePow else 0) := by sorry

-- CANDIDATE v2-0309|Polynomial.Chebyshev.iterate_derivative_U_eval_one_dvd|tc-field-to-commring-domain
example : ∀ {𝔽 : Type u_3} [inst : CommRing 𝔽] (n : ℤ) (k : ℕ),
  ↑(∏ l ∈ Finset.range k, (2 * l + 3)) ∣ ↑(∏ l ∈ Finset.range k, ((n + 1) ^ 2 - (↑l + 1) ^ 2)) * (↑n + 1) := by sorry

-- CANDIDATE v2-0310|Polynomial.Chebyshev.iterate_derivative_U_eval_one_dvd|tc-field-to-divisionring
example : ∀ {𝔽 : Type u_3} [inst : DivisionRing 𝔽] (n : ℤ) (k : ℕ),
  ↑(∏ l ∈ Finset.range k, (2 * l + 3)) ∣ ↑(∏ l ∈ Finset.range k, ((n + 1) ^ 2 - (↑l + 1) ^ 2)) * (↑n + 1) := by sorry

-- CANDIDATE v2-0311|zpowers_eq_top_of_prime_card|tc-group-to-divisionmonoid
example : ∀ {G : Type u_2} [inst : DivisionMonoid G] {p : ℕ} [hp : Fact (Nat.Prime p)],
  Nat.card G = p → ∀ {g : G}, g ≠ 1 → Subgroup.zpowers g = ⊤ := by sorry

-- CANDIDATE v2-0312|zpowers_eq_top_of_prime_card|tc-group-to-monoid
example : ∀ {G : Type u_2} [inst : Monoid G] {p : ℕ} [hp : Fact (Nat.Prime p)],
  Nat.card G = p → ∀ {g : G}, g ≠ 1 → Subgroup.zpowers g = ⊤ := by sorry

-- CANDIDATE v2-0313|Polynomial.aroots_X|tc-isdomain-to-nozerodivisors
example : ∀ {S : Type v} {T : Type w} [inst : CommRing T] [inst_1 : CommRing S] [inst_2 : NoZeroDivisors S] [inst_3 : Algebra T S],
  Polynomial.X.aroots S = {0} := by sorry

-- CANDIDATE v2-0314|Polynomial.Chebyshev.T_eval_zero_of_even|tc-commring-to-ring
example : ∀ (R : Type u_1) [inst : Ring R] {n : ℤ},
  Even n → Polynomial.eval 0 (Polynomial.Chebyshev.T R n) = ↑↑(n / 2).negOnePow := by sorry
