import PsiQ2.GeneralQ.SGCondition
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.NormNum.Prime

/-!
# Strength of the universal prime condition

This module records that a universal proof of `SGCondition` would also prove
the infinitude of Sophie Germain primes.
-/

namespace PsiQ2

/-- The universal form of `SGCondition` would imply infinitely many Sophie
Germain primes.  Dirichlet supplies arbitrarily large primes `q ≡ 1 mod 15`;
for those primes the first two alternatives are composite, so the interval
alternative must produce the Sophie Germain prime. -/
theorem infinite_sophieGermain_of_forall_sgCondition
    (hall : ∀ q : ℕ, q.Prime → 5 ≤ q → SGCondition q) :
    {ℓ : ℕ | ℓ.Prime ∧ (2 * ℓ + 1).Prime}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro n
  obtain ⟨q, hnq, hqprime, hqmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max n 5) (q := 15) (a := 1)
      (by norm_num) (by norm_num)
  have hqgt5 : 5 < q := lt_of_le_of_lt (le_max_right n 5) hnq
  have hqgtn : n < q := lt_of_le_of_lt (le_max_left n 5) hnq
  have hqge1 : 1 ≤ q := by omega
  have h15dvd : 15 ∣ q - 1 := (Nat.modEq_iff_dvd' hqge1).mp hqmod.symm
  obtain ⟨t, ht⟩ := h15dvd
  have hqform : q = 15 * t + 1 := by
    have hsub : q - 1 + 1 = q := Nat.sub_add_cancel hqge1
    calc
      q = q - 1 + 1 := hsub.symm
      _ = 15 * t + 1 := by rw [ht]
  have hcond := hall q hqprime (by omega)
  rcases hcond with hfirst | hrest
  · have h3dvd : 3 ∣ 2 * q + 1 := by
      use 10 * t + 1
      rw [hqform]
      ring
    have h3prime : Nat.Prime 3 := by norm_num
    have heq := (Nat.prime_dvd_prime_iff_eq h3prime hfirst).mp h3dvd
    omega
  · rcases hrest with hsecond | hinterval
    · have h5dvd : 5 ∣ 4 * q + 1 := by
        use 12 * t + 1
        rw [hqform]
        ring
      have h5prime : Nat.Prime 5 := by norm_num
      have heq := (Nat.prime_dvd_prime_iff_eq h5prime hsecond).mp h5dvd
      omega
    · obtain ⟨ℓ, hℓprime, hqℓ, hℓlt, hpℓ⟩ := hinterval
      exact ⟨ℓ, ⟨hℓprime, hpℓ⟩, lt_trans hqgtn hqℓ⟩

end PsiQ2
