import PsiQ2.SophieGermain.AlmostPrime
import PsiQ2.SophieGermain.LowerBound.BrunTruncation
import PsiQ2.SophieGermain.LowerBound.BrunPrimes
import Mathlib.NumberTheory.PrimeCounting

/-!
# The Brun sieve machine for the Sophie Germain congruence sieve

This file assembles the exact finite sieve algebra of Brun's pure sieve for the
sequence `n(2n+1)`, `1 ≤ n ≤ x`, sifted over the primes `p ≤ z`
(`docs/sg_brun_sieve.md` §2.2–2.3): the survivor count as a sum of pointwise
indicators, the rectangular reindexing of the truncated Brun sum as a sum over
subset-products of the primes up to `z`, and **Brun's truncated lower inequality**
— for odd truncation level `t`,

```
sgSurvivorCount x z ≥ ∑_{s ⊆ primesLE z, #s ≤ t} (−1)^#s · A(∏ s)
```

where `A(d)` counts `n ≤ x` with `d ∣ n(2n+1)`. Everything is exact finite
algebra — equalities and explicit inequalities for every `x`, `z`, `t`; no
asymptotic statement appears in this file.
-/

namespace PsiQ2

open Finset

/-- The prime set of the sieve at level `z` of a value `m`: the primes at most
`z` dividing `m`. Survivors are exactly the values whose prime set is empty. -/
def sgPrimeSet (z m : ℕ) : Finset ℕ :=
  (Nat.primesLE z).filter (fun p => p ∣ m)

theorem mem_sgPrimeSet {z m p : ℕ} :
    p ∈ sgPrimeSet z m ↔ p ≤ z ∧ p.Prime ∧ p ∣ m := by
  unfold sgPrimeSet
  rw [Finset.mem_filter, Nat.mem_primesLE]
  constructor
  · intro h
    exact ⟨h.1.1, h.1.2, h.2⟩
  · intro h
    exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩

theorem allPrime_sgPrimeSet (z m : ℕ) : AllPrime (sgPrimeSet z m) :=
  fun _ hp => (mem_sgPrimeSet.mp hp).2.1

theorem sgPrimeSet_subset_primesLE (z m : ℕ) : sgPrimeSet z m ⊆ Nat.primesLE z :=
  fun _ hp => Nat.mem_primesLE.mpr ⟨(mem_sgPrimeSet.mp hp).1, (mem_sgPrimeSet.mp hp).2.1⟩

/-- The survivor condition is exactly emptiness of the prime set
(`docs/sg_brun_sieve.md` §2.2). -/
theorem sgSurvivor_iff_primeSet_empty {x z n : ℕ} :
    sgSurvivor x z n ↔ n ≤ x ∧ sgPrimeSet z (n * (2 * n + 1)) = ∅ := by
  unfold sgSurvivor
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    rw [← Finset.not_nonempty_iff_eq_empty]
    intro hne
    obtain ⟨p, hp⟩ := hne
    rw [mem_sgPrimeSet] at hp
    exact h.2 p hp.2.1 hp.1 hp.2.2
  · intro h
    refine ⟨h.1, ?_⟩
    intro p hpprime hpz hdvd
    have hmem : p ∈ sgPrimeSet z (n * (2 * n + 1)) :=
      mem_sgPrimeSet.mpr ⟨hpz, hpprime, hdvd⟩
    rw [h.2] at hmem
    exact absurd hmem (Finset.notMem_empty p)

/-- The divisibility count of the sieve: the number of `n ∈ [1, x]` with
`d ∣ n(2n+1)`. This is the `A_d` of the classical notation, in exact form. -/
def sgDivCount (x d : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter fun n => d ∣ n * (2 * n + 1)).card

/-- The survivor indicator of the prime set is `1` exactly on survivors. -/
theorem survivorInd_primeSet_eq_one_iff {z n : ℕ} :
    survivorInd (sgPrimeSet z (n * (2 * n + 1))) = 1 ↔
      sgPrimeSet z (n * (2 * n + 1)) = ∅ := by
  unfold survivorInd
  split_ifs with h
  · simp [h]
  · simp [h]

/-- The survivor count is the boolean count of empty prime sets over the
range, in natural numbers. -/
theorem sgSurvivorCount_eq_count_empty_primeSet (x z : ℕ) :
    sgSurvivorCount x z =
      ∑ n ∈ Finset.Icc 1 x, (if sgPrimeSet z (n * (2 * n + 1)) = ∅ then 1 else 0) := by
  classical
  unfold sgSurvivorCount
  rw [Finset.sum_boole]
  congr 1
  apply Finset.filter_congr
  intro n hn
  exact sgSurvivor_iff_primeSet_empty.trans (and_iff_right (Finset.mem_Icc.mp hn).2)

/-- The survivor count is the sum of the pointwise survivor indicators over the
range — the starting point of the sieve expansion. -/
theorem sgSurvivorCount_eq_sum_survivorInd (x z : ℕ) :
    (sgSurvivorCount x z : ℤ) =
      ∑ n ∈ Finset.Icc 1 x, survivorInd (sgPrimeSet z (n * (2 * n + 1))) := by
  classical
  have h := sgSurvivorCount_eq_count_empty_primeSet x z
  have hcast : (sgSurvivorCount x z : ℤ) =
      (∑ n ∈ Finset.Icc 1 x, (if sgPrimeSet z (n * (2 * n + 1)) = ∅ then 1 else 0) : ℕ) := by
    exact_mod_cast h
  rw [hcast]
  push_cast
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold survivorInd
  split_ifs <;> simp_all

/-- The powerset layers nest: the truncated powerset of the prime set is exactly
the truncated powerset of the full sieve range filtered by the subset
condition. -/
theorem powerset_sgPrimeSet_filter_eq (z m t : ℕ) :
    (sgPrimeSet z m).powerset.filter (fun s => s.card ≤ t) =
      ((Nat.primesLE z).powerset.filter (fun s => s.card ≤ t)).filter
        (fun s => s ⊆ sgPrimeSet z m) := by
  ext s
  rw [mem_filter, mem_filter, mem_filter, mem_powerset, mem_powerset]
  constructor
  · rintro ⟨hsub, hcard⟩
    exact ⟨⟨subset_trans hsub (sgPrimeSet_subset_primesLE z m), hcard⟩, hsub⟩
  · rintro ⟨⟨hsubP, hcard⟩, hsub⟩
    exact ⟨hsub, hcard⟩

/-- **The pointwise expansion.** The truncated Brun weight of the prime set of
`m` equals the sum over subsets of the full sieve prime range, with the subset
condition as an indicator — the step that makes the later interchange
rectangular (`docs/sg_brun_sieve.md` §2.3). -/
theorem truncAltSum_primeSet_eq_sum_indicator (z m t : ℕ) :
    truncAltSum (sgPrimeSet z m) t =
      ∑ s ∈ (Nat.primesLE z).powerset.filter (fun s => s.card ≤ t),
        (-1 : ℤ) ^ s.card * (if s ⊆ sgPrimeSet z m then 1 else 0) := by
  unfold truncAltSum
  rw [powerset_sgPrimeSet_filter_eq, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : s ⊆ sgPrimeSet z m <;> simp [hs]

/-- The subset condition on the prime set is the divisibility of the subset
product — the point where the classical divisor `d` appears
(`docs/sg_brun_sieve.md` §2.3). -/
theorem subset_sgPrimeSet_iff_prod_dvd {z m : ℕ} {s : Finset ℕ}
    (hs : s ⊆ Nat.primesLE z) :
    s ⊆ sgPrimeSet z m ↔ (∏ p ∈ s, p) ∣ m := by
  have hsP : AllPrime s := fun p hp =>
    (Nat.mem_primesLE.mp (hs hp)).2
  rw [prod_primes_dvd_iff hsP m]
  constructor
  · intro h p hp
    exact (mem_sgPrimeSet.mp (h hp)).2.2
  · intro h p hp
    have hpz : p ≤ z ∧ p.Prime := Nat.mem_primesLE.mp (hs hp)
    exact mem_sgPrimeSet.mpr ⟨hpz.1, hpz.2, h p hp⟩

/-- **The rectangular interchange.** The sum of the truncated Brun weights over
the range equals the subset-product divisor sum (`docs/sg_brun_sieve.md` §2.3):
each subset `s` of the sieve primes with `#s ≤ t` contributes `(−1)^#s` times
the count of `n` divisible by `∏ s`. The interchange is rectangular because the
subset condition was absorbed into the summand as an indicator. -/
theorem sum_truncAltSum_eq_sum_divCount (x z t : ℕ) :
    ∑ n ∈ Finset.Icc 1 x, truncAltSum (sgPrimeSet z (n * (2 * n + 1))) t =
      ∑ s ∈ (Nat.primesLE z).powerset.filter (fun s => s.card ≤ t),
        (-1 : ℤ) ^ s.card * (sgDivCount x (∏ p ∈ s, p) : ℤ) := by
  classical
  have step1 : ∑ n ∈ Finset.Icc 1 x, truncAltSum (sgPrimeSet z (n * (2 * n + 1))) t =
      ∑ n ∈ Finset.Icc 1 x,
        ∑ s ∈ (Nat.primesLE z).powerset.filter (fun s => s.card ≤ t),
          (-1 : ℤ) ^ s.card * (if s ⊆ sgPrimeSet z (n * (2 * n + 1)) then 1 else 0) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    exact truncAltSum_primeSet_eq_sum_indicator z (n * (2 * n + 1)) t
  rw [step1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [← Finset.mul_sum]
  congr 1
  have hmem : s ⊆ Nat.primesLE z := by
    rw [Finset.mem_filter, mem_powerset] at hs
    exact hs.1
  have hfilter : (Finset.Icc 1 x).filter (fun n => s ⊆ sgPrimeSet z (n * (2 * n + 1))) =
      (Finset.Icc 1 x).filter (fun n => (∏ p ∈ s, p) ∣ n * (2 * n + 1)) := by
    apply Finset.filter_congr
    intro n hn
    exact subset_sgPrimeSet_iff_prod_dvd hmem
  rw [Finset.sum_boole, hfilter]
  rfl

/-- **Brun's truncated lower inequality** (`docs/sg_brun_sieve.md` §2.1–2.3 —
the finite engine of the lower-bound sieve): at odd truncation level, the
survivor count is bounded below by the truncated divisor sum. Exact for every
`x`, `z`, `t`; no analytic input anywhere. -/
theorem sgSurvivorCount_ge_truncated_divsum (x z t : ℕ) (ht : Odd t) :
    (sgSurvivorCount x z : ℤ) ≥
      ∑ s ∈ (Nat.primesLE z).powerset.filter (fun s => s.card ≤ t),
        (-1 : ℤ) ^ s.card * (sgDivCount x (∏ p ∈ s, p) : ℤ) := by
  rw [← sum_truncAltSum_eq_sum_divCount, sgSurvivorCount_eq_sum_survivorInd]
  exact Finset.sum_le_sum fun n _ =>
    truncAltSum_le_survivorInd_of_odd _ ht

end PsiQ2
