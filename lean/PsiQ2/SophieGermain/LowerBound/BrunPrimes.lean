import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Nat.Squarefree

/-!
# Finite algebra of prime-finset products

The finite rearrangement and numerology lemmas the Brun sieve machine needs
(`docs/sg_brun_sieve.md` §2.3, items 2–3): the sieve is indexed by subsets `s`
of the primes up to the sieve level, and the product `∏ s` plays the role of the
squarefree divisor `d` of the classical notation. This file collects, in subset
language:

* the divisibility correspondence `(∏ s ∣ m) ↔ ∀ p ∈ s, p ∣ m`;
* the numerology bound `∏ s ≤ z ^ #s` when all members of `s` are at most `z`;
* the prime-factor computation `(∏ s).primeFactors = s`, hence `ω(∏ s) = #s` —
  the bridge between subset cardinality and the classical truncation parameter.

Everything is finite natural-number algebra; no analytic content.
-/

namespace PsiQ2

open Finset

/-- A finset of primes: every member is prime. This is the indexing type of the
sieve's divisor products. -/
def AllPrime (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, p.Prime

/-- The product of a prime-finset is nonzero. -/
theorem prod_primes_ne_zero {s : Finset ℕ} (hs : AllPrime s) : (∏ p ∈ s, p) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  exact (hs p hp).ne_zero

/-- Each member of a prime-finset divides the product. -/
theorem dvd_prod_primes_of_mem {s : Finset ℕ} {p : ℕ} (hp : p ∈ s) :
    p ∣ ∏ q ∈ s, q :=
  Finset.dvd_prod_of_mem (f := fun q => q) hp

/-- The backward direction of the divisibility correspondence, proved by finset
induction with the coprimality of distinct primes. -/
theorem dvd_prod_primes_of_all_dvd (m : ℕ) (s : Finset ℕ) :
    (∀ p ∈ s, p ∣ m) → AllPrime s → (∏ p ∈ s, p) ∣ m := by
  induction s using Finset.induction with
  | empty =>
      intro _ _
      simp
  | @insert p s' hps ih =>
      intro h hs
      rw [Finset.prod_insert hps]
      refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ (h p (Finset.mem_insert_self p s'))
        (ih (fun q hq => h q (Finset.mem_insert_of_mem hq))
          (fun q hq => hs q (Finset.mem_insert_of_mem hq)))
      rw [Nat.coprime_prod_right_iff]
      intro q hq
      have hpq : p ≠ q := by
        intro hpeq
        subst hpeq
        exact hps hq
      exact (Nat.coprime_primes (hs p (Finset.mem_insert_self p s'))
        (hs q (Finset.mem_insert_of_mem hq))).mpr hpq

/-- **The divisibility correspondence.** For a finset of primes, the product
divides `m` exactly when every member does (`docs/sg_brun_sieve.md` §2.3 — the
reindexing step of the sieve interchange). -/
theorem prod_primes_dvd_iff {s : Finset ℕ} (hs : AllPrime s) (m : ℕ) :
    (∏ p ∈ s, p) ∣ m ↔ ∀ p ∈ s, p ∣ m := by
  constructor
  · intro h p hp
    exact (dvd_prod_primes_of_mem hp).trans h
  · intro h
    exact dvd_prod_primes_of_all_dvd m s h hs

/-- **The numerology bound** (`docs/sg_brun_sieve.md` §2.3 item 3): a product of
`#s` primes each at most `z` is at most `z^#s`. This is what bounds every
truncated divisor product by `z^t` at truncation level `t`. -/
theorem prod_primes_le_pow {s : Finset ℕ} {z : ℕ} (hsz : ∀ p ∈ s, p ≤ z) :
    ∏ p ∈ s, p ≤ z ^ s.card := by
  induction s using Finset.induction with
  | empty => simp
  | @insert p s' hps ih =>
      rw [Finset.prod_insert hps, Finset.card_insert_of_notMem hps, pow_succ]
      have e1 : p ≤ z := hsz p (Finset.mem_insert_self p s')
      have e2 : ∏ q ∈ s', q ≤ z ^ s'.card :=
        ih (fun q hq => hsz q (Finset.mem_insert_of_mem hq))
      calc p * ∏ q ∈ s', q ≤ z * z ^ s'.card := Nat.mul_le_mul e1 e2
        _ = z ^ s'.card * z := mul_comm _ _

/-- **The prime factors of the product are the finset itself** — the bridge
between subset cardinality and the classical `ω` truncation parameter. -/
theorem primeFactors_prod_primes {s : Finset ℕ} (hs : AllPrime s) :
    (∏ p ∈ s, p).primeFactors = s := by
  induction s using Finset.induction with
  | empty =>
      simp
  | @insert p s' hps ih =>
      have hps' : AllPrime s' := fun q hq => hs q (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert hps, Nat.primeFactors_mul
        (hs p (Finset.mem_insert_self p s')).ne_zero (prod_primes_ne_zero hps'),
        (hs p (Finset.mem_insert_self p s')).primeFactors, ih hps']
      exact (Finset.insert_eq p s').symm

/-- The cardinality form: `ω(∏ s) = #s`. -/
theorem card_primeFactors_prod_primes {s : Finset ℕ} (hs : AllPrime s) :
    (∏ p ∈ s, p).primeFactors.card = s.card := by
  rw [primeFactors_prod_primes hs]

/-- The product of a prime-finset is squarefree — the same argument as mathlib's
`squarefree_primorial`. -/
theorem squarefree_prod_primes {s : Finset ℕ} (hs : AllPrime s) :
    Squarefree (∏ p ∈ s, p) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hpq ↦ ?_) (fun p hp ↦ (hs p hp).squarefree)
  simp only [← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (hs p hp) (hs q hq)).mpr hpq

end PsiQ2
