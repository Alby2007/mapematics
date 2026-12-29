import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Find

/-!
# The next prime after a natural number

mathlib does not carry a next-prime function.  This module defines
`Nat.nextPrime q` — the least prime strictly greater than `q` — through
`Nat.find` on Euclid's infinitude of primes, together with the three
anchoring characterization lemmas: the value is prime, it is strictly
greater than the argument, and it is the least such.  With these three
machine-checked the definition cannot be gamed: any function satisfying
them is the genuine next prime.
-/

namespace Nat

/-- Existence input for the next-prime function: Euclid's theorem in the
strict form `∃ r, q < r ∧ r.Prime`. -/
theorem exists_prime_gt (q : ℕ) : ∃ r, q < r ∧ r.Prime := by
  obtain ⟨p, hpq, hp⟩ := exists_infinite_primes (q + 1)
  exact ⟨p, lt_of_lt_of_le (by omega : q < q + 1) hpq, hp⟩

/-- The least prime strictly greater than `q`, through `Nat.find` on
Euclid's infinitude of primes. -/
noncomputable def nextPrime (q : ℕ) : ℕ :=
  Nat.find (exists_prime_gt q)

/-- First anchor: the next prime is prime. -/
theorem nextPrime_prime (q : ℕ) : (q.nextPrime).Prime :=
  (Nat.find_spec (exists_prime_gt q)).2

/-- Second anchor: the next prime is strictly greater than the argument. -/
theorem lt_nextPrime (q : ℕ) : q < q.nextPrime :=
  (Nat.find_spec (exists_prime_gt q)).1

/-- Third anchor: minimality — every prime strictly above `q` is at least
the next prime. -/
theorem nextPrime_le_of_prime_lt {q r : ℕ} (hr : r.Prime) (hqr : q < r) :
    q.nextPrime ≤ r :=
  Nat.find_min' (exists_prime_gt q) ⟨hqr, hr⟩

/-- No prime lies strictly between `q` and `q.nextPrime`. -/
theorem not_prime_of_lt_nextPrime {q r : ℕ} (hqr : q < r) (hrq : r < q.nextPrime) :
    ¬ r.Prime := by
  intro hr
  exact not_le_of_gt hrq (nextPrime_le_of_prime_lt hr hqr)

end Nat
