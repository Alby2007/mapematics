import Mathlib

-- CANDIDATE v2-0270|isCyclic_of_prime_card|tc-group-to-monoid
example : ∀ {α : Type u_1} [inst : Monoid α] {p : ℕ} [hp : Fact (Nat.Prime p)], Nat.card α = p → IsCyclic α := by sorry

-- CANDIDATE v2-0271|Polynomial.aeval_algebraMap_eq_zero_iff|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u_1} {A : Type u_2} (B : Type u_3) [inst : CommSemiring R] [inst_1 : CommSemiring A] [inst_2 : Semiring B]
  [inst_3 : Algebra R A] [inst_4 : Algebra A B] [inst_5 : Algebra R B] [IsScalarTower R A B] [NoZeroDivisors A]
  [Module.IsTorsionFree A B] [Nontrivial B] (x : A) (p : Polynomial R),
  (Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0 := by sorry

-- CANDIDATE v2-0272|Polynomial.Chebyshev.S_eval_neg_two|tc-commring-to-ring
example : ∀ (R : Type u_1) [inst : Ring R] (n : ℤ),
  Polynomial.eval (-2) (Polynomial.Chebyshev.S R n) = ↑↑n.negOnePow * (↑n + 1) := by sorry

-- CANDIDATE v2-0273|Polynomial.C_div|tc-field-to-commring-domain
example : ∀ {R : Type u} {a b : R} [inst : CommRing R], Polynomial.C (a / b) = Polynomial.C a / Polynomial.C b := by sorry

-- CANDIDATE v2-0274|Polynomial.C_div|tc-field-to-divisionring
example : ∀ {R : Type u} {a b : R} [inst : DivisionRing R], Polynomial.C (a / b) = Polynomial.C a / Polynomial.C b := by sorry

-- CANDIDATE v2-0275|leftCoset_eq_iff|tc-group-to-divisionmonoid
example : ∀ {α : Type u_1} [inst : DivisionMonoid α] (s : Subgroup α) {x y : α}, x • ↑s = y • ↑s ↔ x⁻¹ * y ∈ s := by sorry

-- CANDIDATE v2-0276|leftCoset_eq_iff|tc-group-to-monoid
example : ∀ {α : Type u_1} [inst : Monoid α] (s : Subgroup α) {x y : α}, x • ↑s = y • ↑s ↔ x⁻¹ * y ∈ s := by sorry

-- CANDIDATE v2-0277|Polynomial.aeval_eq_zero_of_mem_rootSet|tc-isdomain-to-nozerodivisors
example : ∀ {S : Type v} {T : Type w} [inst : CommRing T] {p : Polynomial T} [inst_1 : CommRing S] [inst_2 : NoZeroDivisors S]
  [inst_3 : Algebra T S] {a : S}, a ∈ p.rootSet S → (Polynomial.aeval a) p = 0 := by sorry

-- CANDIDATE v2-0278|Polynomial.Chebyshev.S_eval_two|tc-commring-to-ring
example : ∀ (R : Type u_1) [inst : Ring R] (n : ℤ), Polynomial.eval 2 (Polynomial.Chebyshev.S R n) = ↑n + 1 := by sorry

-- CANDIDATE v2-0279|Polynomial.C_mul_dvd|tc-field-to-commring-domain
example : ∀ {R : Type u} {a : R} [inst : CommRing R] {p q : Polynomial R}, a ≠ 0 → (Polynomial.C a * p ∣ q ↔ p ∣ q) := by sorry

-- CANDIDATE v2-0280|Polynomial.C_mul_dvd|tc-field-to-divisionring
example : ∀ {R : Type u} {a : R} [inst : DivisionRing R] {p q : Polynomial R}, a ≠ 0 → (Polynomial.C a * p ∣ q ↔ p ∣ q) := by sorry

-- CANDIDATE v2-0281|nat_card_alternatingGroup|tc-group-to-divisionmonoid
example : ∀ {α : Type u_1} [inst : Fintype α] [inst_1 : DecidableEq α] [Nontrivial α],
  Nat.card ↥(alternatingDivisionMonoid α) = (Nat.card α).factorial / 2 := by sorry

-- CANDIDATE v2-0282|nat_card_alternatingGroup|tc-group-to-monoid
example : ∀ {α : Type u_1} [inst : Fintype α] [inst_1 : DecidableEq α] [Nontrivial α],
  Nat.card ↥(alternatingMonoid α) = (Nat.card α).factorial / 2 := by sorry

-- CANDIDATE v2-0283|Polynomial.aeval_primPart_eq_zero|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u_1} [inst : CommRing R] [inst_1 : NormalizedGCDMonoid R] {S : Type u_2} [inst_2 : Ring S] [NoZeroDivisors S]
  [inst_4 : Algebra R S] [Module.IsTorsionFree R S] {p : Polynomial R} {s : S},
  p ≠ 0 → (Polynomial.aeval s) p = 0 → (Polynomial.aeval s) p.primPart = 0 := by sorry

-- CANDIDATE v2-0284|Polynomial.Chebyshev.T_eval_neg|tc-commring-to-ring
example : ∀ (R : Type u_1) [inst : Ring R] (n : ℤ) (x : R),
  Polynomial.eval (-x) (Polynomial.Chebyshev.T R n) = ↑↑n.negOnePow * Polynomial.eval x (Polynomial.Chebyshev.T R n) := by sorry
