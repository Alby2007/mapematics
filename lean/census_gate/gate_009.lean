import Mathlib

-- @@v2-0293|pow_card_eq_one|tc-group-to-divisionmonoid
example : ∀ {G : Type u_1} [inst : DivisionMonoid G] [inst_1 : Fintype G] {x : G}, x ^ Fintype.card G = 1 := by sorry

-- @@v2-0294|pow_card_eq_one|tc-group-to-monoid
example : ∀ {G : Type u_1} [inst : Monoid G] [inst_1 : Fintype G] {x : G}, x ^ Fintype.card G = 1 := by sorry

-- @@v2-0295|Polynomial.aroots_C|tc-isdomain-to-nozerodivisors
example : ∀ {S : Type v} {T : Type w} [inst : CommRing T] [inst_1 : CommRing S] [inst_2 : NoZeroDivisors S] [inst_3 : Algebra T S]
  (a : T), (Polynomial.C a).aroots S = 0 := by sorry

-- @@v2-0297|Polynomial.Chebyshev.iterate_derivative_T_eval_one_dvd|tc-field-to-commring-domain
example : ∀ {𝔽 : Type u_3} [inst : CommRing 𝔽] [IsDomain 𝔽] (n : ℤ) (k : ℕ),
  ↑(∏ l ∈ Finset.range k, (2 * l + 1)) ∣ ↑(∏ l ∈ Finset.range k, (n ^ 2 - ↑l ^ 2)) := by sorry

-- @@v2-0298|Polynomial.Chebyshev.iterate_derivative_T_eval_one_dvd|tc-field-to-divisionring
example : ∀ {𝔽 : Type u_3} [inst : DivisionRing 𝔽] (n : ℤ) (k : ℕ),
  ↑(∏ l ∈ Finset.range k, (2 * l + 1)) ∣ ↑(∏ l ∈ Finset.range k, (n ^ 2 - ↑l ^ 2)) := by sorry

-- @@v2-0299|two_mul_nat_card_alternatingGroup|tc-group-to-divisionmonoid
example : ∀ {α : Type u_1} [inst : Fintype α] [inst_1 : DecidableEq α] [Nontrivial α],
  2 * Nat.card ↥(alternatingDivisionMonoid α) = Nat.card (Equiv.Perm α) := by sorry

-- @@v2-0300|two_mul_nat_card_alternatingGroup|tc-group-to-monoid
example : ∀ {α : Type u_1} [inst : Fintype α] [inst_1 : DecidableEq α] [Nontrivial α],
  2 * Nat.card ↥(alternatingMonoid α) = Nat.card (Equiv.Perm α) := by sorry

-- @@v2-0301|Polynomial.aroots_C_mul|tc-isdomain-to-nozerodivisors
example : ∀ {S : Type v} {T : Type w} [inst : CommRing T] [NoZeroDivisors T] [inst_2 : CommRing S] [inst_3 : IsDomain S]
  [inst_4 : Algebra T S] [Module.IsTorsionFree T S] {a : T} (p : Polynomial T),
  a ≠ 0 → (Polynomial.C a * p).aroots S = p.aroots S := by sorry

-- @@v2-0303|Polynomial.Chebyshev.iterate_derivative_T_eval_one_eq_div|tc-field-to-commring-domain
example : ∀ {𝔽 : Type u_3} [inst : CommRing 𝔽] [IsDomain 𝔽] [CharZero 𝔽] (n : ℤ) (k : ℕ),
  Polynomial.eval 1 ((⇑Polynomial.derivative)^[k] (Polynomial.Chebyshev.T 𝔽 n)) =
    ↑(∏ l ∈ Finset.range k, (n ^ 2 - ↑l ^ 2)) / ↑(∏ l ∈ Finset.range k, (2 * l + 1)) := by sorry

-- @@v2-0304|Polynomial.Chebyshev.iterate_derivative_T_eval_one_eq_div|tc-field-to-divisionring
example : ∀ {𝔽 : Type u_3} [inst : DivisionRing 𝔽] [CharZero 𝔽] (n : ℤ) (k : ℕ),
  Polynomial.eval 1 ((⇑Polynomial.derivative)^[k] (Polynomial.Chebyshev.T 𝔽 n)) =
    ↑(∏ l ∈ Finset.range k, (n ^ 2 - ↑l ^ 2)) / ↑(∏ l ∈ Finset.range k, (2 * l + 1)) := by sorry

-- @@v2-0305|zpow_add|tc-group-to-divisionmonoid
example : ∀ {G : Type u_3} [inst : DivisionMonoid G] (a : G) (m n : ℤ), a ^ (m + n) = a ^ m * a ^ n := by sorry

-- @@v2-0307|Polynomial.aroots_C_mul_X_pow|tc-isdomain-to-nozerodivisors
example : ∀ {S : Type v} {T : Type w} [inst : CommRing T] [NoZeroDivisors T] [inst_2 : CommRing S] [inst_3 : IsDomain S]
  [inst_4 : Algebra T S] [Module.IsTorsionFree T S] {a : T},
  a ≠ 0 → ∀ (n : ℕ), (Polynomial.C a * Polynomial.X ^ n).aroots S = n • {0} := by sorry

-- @@v2-0308|Polynomial.Chebyshev.T_eval_zero|tc-commring-to-ring
example : ∀ (R : Type u_1) [inst : Ring R] (n : ℤ),
  Polynomial.eval 0 (Polynomial.Chebyshev.T R n) = ↑(if Even n then ↑(n / 2).negOnePow else 0) := by sorry

-- @@v2-0309|Polynomial.Chebyshev.iterate_derivative_U_eval_one_dvd|tc-field-to-commring-domain
example : ∀ {𝔽 : Type u_3} [inst : CommRing 𝔽] [IsDomain 𝔽] (n : ℤ) (k : ℕ),
  ↑(∏ l ∈ Finset.range k, (2 * l + 3)) ∣ ↑(∏ l ∈ Finset.range k, ((n + 1) ^ 2 - (↑l + 1) ^ 2)) * (↑n + 1) := by sorry

-- @@v2-0310|Polynomial.Chebyshev.iterate_derivative_U_eval_one_dvd|tc-field-to-divisionring
example : ∀ {𝔽 : Type u_3} [inst : DivisionRing 𝔽] (n : ℤ) (k : ℕ),
  ↑(∏ l ∈ Finset.range k, (2 * l + 3)) ∣ ↑(∏ l ∈ Finset.range k, ((n + 1) ^ 2 - (↑l + 1) ^ 2)) * (↑n + 1) := by sorry
