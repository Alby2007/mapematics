import PsiQ2.SophieGermain.LowerBound.BrunSieve
import PsiQ2.SophieGermain.SieveAP
import PsiQ2.SophieGermain.Sieve

/-!
# Distribution in arithmetic progressions and the main-term decomposition

The second half of the exact sieve machine (`docs/sg_brun_sieve.md` §2.3,
items 1–2): the arithmetic-progression distribution law for the sequence
`n(2n+1)`, obtained as the degenerate `ℓ = 1` specialization of the project's
existing `SieveAP` machinery — exact equidistribution of integers in residue
classes, no deep input — and the decomposition of the truncated divisor sum
into a main term and an explicitly bounded remainder.

Everything here is still exact finite algebra: statements for every `x`, `z`,
`t` with explicit error control, no asymptotics.
-/

namespace PsiQ2

open Finset

/-- The plain congruence count is the `ℓ = 1` case of the arithmetic-progression
count: the modulus-1 condition is vacuous. -/
theorem sgDivCount_eq_ap_special (x d : ℕ) :
    sgDivCount x d =
      ((Finset.Icc 1 x).filter fun n : ℕ => n ≡ 0 [MOD 1] ∧ d ∣ n * (2 * n + 1)).card := by
  unfold sgDivCount
  congr 1
  apply Finset.filter_congr
  intro n _
  exact (and_iff_right Nat.modEq_one).symm

/-- **The distribution law for the Sophie Germain sequence, exact form**
(`docs/sg_brun_sieve.md` §2.2): for squarefree `d`, the count of `n ≤ x` with
`d ∣ n(2n+1)` differs from the sieve mean `x·ν(d)` by at most `2^{ω(d)}`. The
proof is the `ℓ = 1` specialization of the project's CRT machinery — integers
are exactly equidistributed in residue classes, so no deep input enters. -/
theorem sgDivCount_sub_mean_abs_le (x d : ℕ) [NeZero d] (hsq : Squarefree d) :
    |(sgDivCount x d : ℝ) - (x : ℝ) * sgNu d| ≤ (2 : ℝ) ^ d.primeFactors.card := by
  have hcop : d.Coprime 1 := Nat.coprime_one_right d
  have h := sgAPCount_sub_sgNu_mean_abs_le_two_pow_primeFactors_card x d 1 0 hcop hsq
  rw [sgDivCount_eq_ap_special]
  simp only [Nat.cast_one, div_one] at h
  exact h

/-- The truncated index set of Brun's sieve at level `z`, truncation `t`:
subsets of the primes up to `z` of cardinality at most `t`. -/
def brunTruncSet (z t : ℕ) : Finset (Finset ℕ) :=
  (Nat.primesLE z).powerset.filter (fun s => s.card ≤ t)

/-- **The truncated main term** (`docs/sg_brun_sieve.md` §2.3 item 1): the
finite signed sum of the sieve density over truncated subset-products. Its
distance to the Euler product is the subject of the asymptotic analysis; here
it is simply the exact finite definition. -/
noncomputable def sgBrunMainTerm (z t : ℕ) : ℝ :=
  ∑ s ∈ brunTruncSet z t, (-1 : ℝ) ^ s.card * sgNu (∏ p ∈ s, p)

/-- The explicit remainder aggregate: the sum of the per-term error bounds
`2^{#s}` over the truncated index set. -/
noncomputable def sgBrunRemSum (z t : ℕ) : ℝ :=
  ∑ s ∈ brunTruncSet z t, (2 : ℝ) ^ s.card

/-- Every member of a truncation-layer subset is prime. -/
theorem allPrime_of_mem_brunTruncSet {z t : ℕ} {s : Finset ℕ}
    (hs : s ∈ brunTruncSet z t) : AllPrime s := by
  unfold brunTruncSet at hs
  rw [Finset.mem_filter, mem_powerset] at hs
  exact fun p hp => (Nat.mem_primesLE.mp (hs.1 hp)).2

/-- Members of truncation-layer subsets are at most `z`. -/
theorem le_of_mem_of_mem_brunTruncSet {z t : ℕ} {s : Finset ℕ}
    (hs : s ∈ brunTruncSet z t) : ∀ p ∈ s, p ≤ z := by
  unfold brunTruncSet at hs
  rw [Finset.mem_filter, mem_powerset] at hs
  exact fun p hp => (Nat.mem_primesLE.mp (hs.1 hp)).1

/-- The cardinality of a truncation-layer subset is at most `t`. -/
theorem card_le_of_mem_brunTruncSet {z t : ℕ} {s : Finset ℕ}
    (hs : s ∈ brunTruncSet z t) : s.card ≤ t := by
  unfold brunTruncSet at hs
  rw [Finset.mem_filter] at hs
  exact hs.2

/-- **The exact decomposition of the truncated divisor sum into main term plus
remainder** — the algebraic heart of the sieve machine (`docs/sg_brun_sieve.md`
§2.3 item 4). Each count is its mean plus an error, and the signed sums
separate exactly. -/
theorem brun_truncated_divsum_eq_main_add_err (x z t : ℕ) :
    ∑ s ∈ brunTruncSet z t, (-1 : ℝ) ^ s.card * (sgDivCount x (∏ p ∈ s, p) : ℝ) =
      (x : ℝ) * sgBrunMainTerm z t +
        ∑ s ∈ brunTruncSet z t, (-1 : ℝ) ^ s.card *
          ((sgDivCount x (∏ p ∈ s, p) : ℝ) - (x : ℝ) * sgNu (∏ p ∈ s, p)) := by
  unfold sgBrunMainTerm
  rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

/-- The truncated divisor sum in the Brun inequality, transported to the reals
— the integer-valued inequality cast exactly. -/
theorem brun_inequality_real (x z t : ℕ) (ht : Odd t) :
    (sgSurvivorCount x z : ℝ) ≥
      ∑ s ∈ brunTruncSet z t, (-1 : ℝ) ^ s.card * (sgDivCount x (∏ p ∈ s, p) : ℝ) := by
  have h := sgSurvivorCount_ge_truncated_divsum x z t ht
  exact_mod_cast h

/-- **The main-term/remainder assembly** (`docs/sg_brun_sieve.md` §2.3 item 4 —
the endpoint of the exact machine): at odd truncation level,

```
sgSurvivorCount x z ≥ x·M_t(z) − R_t(z)
```

with `M_t` the truncated main term and `R_t` the explicit remainder aggregate.
Exact for all `x`, `z`, `t`; the asymptotic questions of which parameters make
the right side positive are the content of the next layer, not this one. -/
theorem sgSurvivorCount_ge_main_sub_rem (x z t : ℕ) (ht : Odd t) :
    (sgSurvivorCount x z : ℝ) ≥
      (x : ℝ) * sgBrunMainTerm z t - sgBrunRemSum z t := by
  have hrem : |∑ s ∈ brunTruncSet z t, (-1 : ℝ) ^ s.card *
        ((sgDivCount x (∏ p ∈ s, p) : ℝ) - (x : ℝ) * sgNu (∏ p ∈ s, p))| ≤
      sgBrunRemSum z t := by
    unfold sgBrunRemSum
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun s hs => ?_
    have hsP := allPrime_of_mem_brunTruncSet hs
    have hsq := squarefree_prod_primes hsP
    have hne : (∏ p ∈ s, p) ≠ 0 := prod_primes_ne_zero hsP
    have hI : NeZero (∏ p ∈ s, p) := ⟨hne⟩
    have hdist := sgDivCount_sub_mean_abs_le x (∏ p ∈ s, p) hsq
    rw [card_primeFactors_prod_primes hsP] at hdist
    calc |(-1 : ℝ) ^ s.card *
          ((sgDivCount x (∏ p ∈ s, p) : ℝ) - (x : ℝ) * sgNu (∏ p ∈ s, p))|
        = |(sgDivCount x (∏ p ∈ s, p) : ℝ) - (x : ℝ) * sgNu (∏ p ∈ s, p)| := by
          rw [abs_mul, abs_neg_one_pow, one_mul]
      _ ≤ (2 : ℝ) ^ s.card := hdist
  have hle : (x : ℝ) * sgBrunMainTerm z t - sgBrunRemSum z t ≤
      ∑ s ∈ brunTruncSet z t, (-1 : ℝ) ^ s.card * (sgDivCount x (∏ p ∈ s, p) : ℝ) := by
    rw [brun_truncated_divsum_eq_main_add_err]
    have habs := neg_abs_le (∑ s ∈ brunTruncSet z t, (-1 : ℝ) ^ s.card *
      ((sgDivCount x (∏ p ∈ s, p) : ℝ) - (x : ℝ) * sgNu (∏ p ∈ s, p)))
    linarith [hrem]
  exact hle.trans (brun_inequality_real x z t ht)

end PsiQ2
