/-
Copyright (c) 2026 Albert Zeyer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PsiQ2.SophieGermain.LowerBound.BrunDistribution
import PsiQ2.SophieGermain.MertensUpper

/-!
# The truncated main term against the Euler product

Workstream 5 of Brief 45, first half (`docs/sg_brun_sieve.md` §2.4 items 1–2):
the exact finite comparison of the truncated main term `sgBrunMainTerm z t`
with the Euler product `sgEulerProduct z`, the Rankin-type tail bound, and the
explicit lower bound for the product itself. Everything here is an exact finite
statement or an explicit inequality — no asymptotic notation anywhere.

## Main declarations

* `sgEulerProduct`: the product `∏_{p ≤ z} (1 − ν(p))`.
* `sgNu_prod_primes`: multiplicativity of `sgNu` over subset-products of primes.
* `powerset_signed_sum_eq_eulerProduct`: the full signed powerset sum is the
  Euler product exactly.
* `sgBrunMainTerm_eq_eulerProduct_sub_tail`: `M_t(z) = V(z) − tail`, exact.
* `abs_tail_le_rankin`: the Rankin-type bound on the tail.
* `sgEulerProduct_lower`: the explicit product lower bound.
-/

open Finset Real Nat ArithmeticFunction

namespace PsiQ2

/-- The Euler product of the sieve dimension-2 density over primes up to `z`. -/
noncomputable def sgEulerProduct (z : ℕ) : ℝ :=
  ∏ p ∈ Nat.primesLE z, (1 - sgNu p)

/-- The prime reciprocal sum over `primesLE z` agrees with the project's real
analytic object at the natural `z` — the `range`/`Icc` conversion. -/
theorem sum_primesLE_reciprocal_eq_primeReciprocalSum (z : ℕ) :
    ∑ p ∈ Nat.primesLE z, (1 : ℝ) / p = primeReciprocalSum z := by
  unfold primeReciprocalSum
  rw [Nat.primesLE_eq_filter_range, Nat.floor_natCast]
  congr 1
  ext p
  simp only [mem_filter, mem_range, mem_Icc, Nat.lt_succ_iff, zero_le, true_and]

/-- The explicit upper Mertens input transported to `primesLE` sums. -/
theorem sum_primesLE_reciprocal_le {z : ℕ} (hz : 3 ≤ z) :
    ∑ p ∈ Nat.primesLE z, (1 : ℝ) / p ≤ 8 * Real.log (Real.log z) + 20 := by
  rw [sum_primesLE_reciprocal_eq_primeReciprocalSum]
  exact primeReciprocalSum_le_eight_log_log_add_twenty (by exact_mod_cast hz)

/-- `sgNu` is multiplicative over products of distinct primes: for a finset of
primes, `sgNu` of the product is the product of the values. -/
theorem sgNu_prod_primes {s : Finset ℕ} (hs : AllPrime s) :
    sgNu (∏ p ∈ s, p) = ∏ p ∈ s, sgNu p := by
  refine IsMultiplicative.map_prod id sgNu_mult s ?_
  intro p hp q hq hpq
  simp only [Function.onFun, id_eq]
  exact (Nat.coprime_primes (hs p hp) (hs q hq)).mpr hpq

/-- The sieve density at a prime is at most `2/p`. -/
theorem sgNu_le_two_div {p : ℕ} (hp : p.Prime) : sgNu p ≤ 2 / p := by
  rw [sgNu_apply_prime hp]
  split_ifs with hp2
  · subst p; norm_num
  · exact le_rfl

/-- The full signed powerset sum of the prime-local densities is the Euler
product — the untruncated sieve identity, exact. -/
theorem powerset_signed_sum_eq_eulerProduct (z : ℕ) :
    ∑ s ∈ (Nat.primesLE z).powerset, (-1 : ℝ) ^ s.card * ∏ p ∈ s, sgNu p =
      sgEulerProduct z := by
  calc
    ∑ s ∈ (Nat.primesLE z).powerset, (-1 : ℝ) ^ s.card * ∏ p ∈ s, sgNu p =
        ∑ s ∈ (Nat.primesLE z).powerset, ∏ p ∈ s, (-sgNu p) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.prod_neg]
    _ = ∏ p ∈ Nat.primesLE z, (1 + (-sgNu p)) := (prod_one_add _).symm
    _ = sgEulerProduct z := by
      unfold sgEulerProduct
      refine Finset.prod_congr rfl fun p _ => ?_
      ring

/-- The truncated-away part of the signed powerset sum: subsets of size greater
than the truncation level. Exact finite object; the Rankin bound below is what
makes it small. -/
noncomputable def sgBrunTail (z t : ℕ) : ℝ :=
  ∑ s ∈ (Nat.primesLE z).powerset.filter (fun s => t < s.card),
    (-1 : ℝ) ^ s.card * sgNu (∏ p ∈ s, p)

/-- Every member of a powerset of `primesLE z` is a finset of primes. -/
theorem allPrime_of_mem_powerset_primesLE {z : ℕ} {s : Finset ℕ}
    (hs : s ∈ (Nat.primesLE z).powerset) : AllPrime s := by
  intro p hp
  exact (Nat.mem_primesLE.mp ((mem_powerset.mp hs) hp)).2

/-- **The exact main-term decomposition**: the truncated main term is the Euler
product minus the tail, for all parameters. -/
theorem sgBrunMainTerm_eq_eulerProduct_sub_tail (z t : ℕ) :
    sgBrunMainTerm z t = sgEulerProduct z - sgBrunTail z t := by
  have hsplit : (Nat.primesLE z).powerset =
      brunTruncSet z t ∪ (Nat.primesLE z).powerset.filter (fun s => t < s.card) := by
    unfold brunTruncSet
    ext s
    simp only [mem_union, mem_powerset, mem_filter]
    constructor
    · intro hs
      by_cases hcard : s.card ≤ t
      · exact Or.inl ⟨hs, hcard⟩
      · exact Or.inr ⟨hs, by omega⟩
    · intro h
      rcases h with ⟨hs, _⟩ | ⟨hs, _⟩ <;> exact hs
  have hdisj : Disjoint (brunTruncSet z t)
      ((Nat.primesLE z).powerset.filter (fun s => t < s.card)) := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb hab
    subst hab
    have h1 := card_le_of_mem_brunTruncSet ha
    have h2 : t < a.card := by
      have := (mem_filter.mp hb).2
      exact this
    omega
  have hfull : ∑ s ∈ (Nat.primesLE z).powerset, (-1 : ℝ) ^ s.card * sgNu (∏ p ∈ s, p) =
      sgEulerProduct z := by
    rw [← powerset_signed_sum_eq_eulerProduct z]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [sgNu_prod_primes (allPrime_of_mem_powerset_primesLE hs)]
  unfold sgBrunMainTerm sgBrunTail
  rw [hsplit, Finset.sum_union hdisj] at hfull
  linarith

/-- The sieve density of a product of distinct primes is positive. -/
theorem sgNu_prod_primes_pos {s : Finset ℕ} (hs : AllPrime s) :
    0 < sgNu (∏ p ∈ s, p) := by
  rw [sgNu_prod_primes hs]
  exact Finset.prod_pos fun p hp => sgNu_pos_of_prime (hs p hp)

/-- The tail in absolute value is at most the weighted count with weights
`2/p` — the pointwise comparison feeding the Rankin argument. -/
theorem abs_sgBrunTail_le_weighted (z t : ℕ) :
    |sgBrunTail z t| ≤
      ∑ s ∈ (Nat.primesLE z).powerset.filter (fun s => t < s.card),
        ∏ p ∈ s, (2 : ℝ) / p := by
  unfold sgBrunTail
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun s hs => ?_
  have hsP := allPrime_of_mem_powerset_primesLE (mem_filter.mp hs).1
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (sgNu_prod_primes_pos hsP), sgNu_prod_primes hsP]
  refine Finset.prod_le_prod₀ (fun p hp => (sgNu_pos_of_prime (hsP p hp)).le) fun p hp => ?_
  exact sgNu_le_two_div (hsP p hp)

/-- **The Rankin trick** (`docs/sg_brun_sieve.md` §2.4 item 1): the weighted
tail count, cleared of denominators, is bounded by the factored product over
all subsets — no factorial rearrangement needed, since the exponential weight
`3^{#s}` dominates the tail indicator and the weighted sum factorizes exactly.
The division by `3^{t+1}` is performed once, downstream. -/
theorem weighted_tail_mul_le_rankin (z t : ℕ) :
    (3 : ℝ) ^ (t + 1) *
        ∑ s ∈ (Nat.primesLE z).powerset.filter (fun s => t < s.card),
          ∏ p ∈ s, (2 : ℝ) / p ≤
      ∏ p ∈ Nat.primesLE z, (1 + (6 : ℝ) / p) := by
  have hstep1 : ∀ s ∈ (Nat.primesLE z).powerset.filter (fun s => t < s.card),
      (3 : ℝ) ^ (t + 1) * ∏ p ∈ s, (2 : ℝ) / p ≤ ∏ p ∈ s, (6 : ℝ) / p := by
    intro s hs
    have hcard : t + 1 ≤ s.card := (mem_filter.mp hs).2
    have hsP := allPrime_of_mem_powerset_primesLE (mem_filter.mp hs).1
    have hprod_pos : (0 : ℝ) < ∏ p ∈ s, (2 : ℝ) / p :=
      Finset.prod_pos fun p hp =>
        div_pos zero_lt_two (by exact_mod_cast (hsP p hp).pos)
    have hexp : ∏ p ∈ s, (6 : ℝ) / p = 3 ^ s.card * ∏ p ∈ s, (2 : ℝ) / p := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      ring
    rw [hexp]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hcard) hprod_pos.le
  calc (3 : ℝ) ^ (t + 1) *
        ∑ s ∈ (Nat.primesLE z).powerset.filter (fun s => t < s.card),
          ∏ p ∈ s, (2 : ℝ) / p
      = ∑ s ∈ (Nat.primesLE z).powerset.filter (fun s => t < s.card),
          (3 : ℝ) ^ (t + 1) * ∏ p ∈ s, (2 : ℝ) / p := by
        rw [Finset.mul_sum]
    _ ≤ ∑ s ∈ (Nat.primesLE z).powerset.filter (fun s => t < s.card),
          ∏ p ∈ s, (6 : ℝ) / p :=
        Finset.sum_le_sum hstep1
    _ ≤ ∑ s ∈ (Nat.primesLE z).powerset, ∏ p ∈ s, (6 : ℝ) / p := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
        intro s _ _
        exact Finset.prod_nonneg fun p _ => by positivity
    _ = ∏ p ∈ Nat.primesLE z, (1 + (6 : ℝ) / p) := by
        exact prod_one_add (Nat.primesLE z) |>.symm

/-- The factored product is at most the exponential of the prime sum — the
classical `1 + x ≤ e^x` comparison, factor by factor. -/
theorem prod_one_add_six_div_le_exp (z : ℕ) :
    ∏ p ∈ Nat.primesLE z, (1 + (6 : ℝ) / p) ≤
      Real.exp (∑ p ∈ Nat.primesLE z, (6 : ℝ) / p) := by
  rw [Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun p _ => by positivity) fun p _ => ?_
  linarith [Real.add_one_le_exp ((6 : ℝ) / p)]

/-- The weighted prime sum with weights `6/p`, explicitly bounded by the
project's Mertens input. -/
theorem sum_six_div_primesLE_le {z : ℕ} (hz : 3 ≤ z) :
    ∑ p ∈ Nat.primesLE z, (6 : ℝ) / p ≤ 48 * Real.log (Real.log z) + 120 := by
  have h := sum_primesLE_reciprocal_le hz
  have h6 : ∑ p ∈ Nat.primesLE z, (6 : ℝ) / p =
      6 * ∑ p ∈ Nat.primesLE z, (1 : ℝ) / p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [h6]
  linarith

/-- **The tail estimate** (`docs/sg_brun_sieve.md` §2.4 item 1): the truncated
main term's tail is exponentially small in the truncation level against a
power of `log z`, in exact explicit form. -/
theorem abs_sgBrunTail_le_exp_div_pow {z : ℕ} (hz : 3 ≤ z) (t : ℕ) :
    |sgBrunTail z t| ≤
      Real.exp (48 * Real.log (Real.log z) + 120) / 3 ^ (t + 1) := by
  have h1 := abs_sgBrunTail_le_weighted z t
  have h2 := weighted_tail_mul_le_rankin z t
  have h3 := prod_one_add_six_div_le_exp z
  have h4 := sum_six_div_primesLE_le hz
  have hpow : (0 : ℝ) < 3 ^ (t + 1) := by positivity
  have hw_le : ∑ s ∈ (Nat.primesLE z).powerset.filter (fun s => t < s.card),
        ∏ p ∈ s, (2 : ℝ) / p ≤
      (∏ p ∈ Nat.primesLE z, (1 + (6 : ℝ) / p)) / 3 ^ (t + 1) := by
    rw [le_div_iff₀ hpow, mul_comm]
    exact h2
  have hexp_mono : Real.exp (∑ p ∈ Nat.primesLE z, (6 : ℝ) / p) ≤
      Real.exp (48 * Real.log (Real.log z) + 120) :=
    Real.exp_le_exp.mpr h4
  calc |sgBrunTail z t|
      ≤ ∑ s ∈ (Nat.primesLE z).powerset.filter (fun s => t < s.card),
          ∏ p ∈ s, (2 : ℝ) / p := h1
    _ ≤ (∏ p ∈ Nat.primesLE z, (1 + (6 : ℝ) / p)) / 3 ^ (t + 1) := hw_le
    _ ≤ Real.exp (∑ p ∈ Nat.primesLE z, (6 : ℝ) / p) / 3 ^ (t + 1) := by
        exact div_le_div_of_nonneg_right h3 hpow.le
    _ ≤ Real.exp (48 * Real.log (Real.log z) + 120) / 3 ^ (t + 1) := by
        exact div_le_div_of_nonneg_right hexp_mono hpow.le

/-- The elementary logarithm inequality powering the product lower bound: for
`0 < u ≤ 1/2`, `-log(1-u) ≤ u + 2u²`. Proved from mathlib's
`1 − x⁻¹ ≤ log x` and the quadratic comparison `1/(1−u) ≤ 1 + 2u`. -/
theorem neg_log_one_sub_le_add_two_sq {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 2) :
    -Real.log (1 - u) ≤ u + 2 * u ^ 2 := by
  have h1 : (0 : ℝ) < 1 - u := by linarith
  have hlog : -u / (1 - u) ≤ Real.log (1 - u) := by
    have h := Real.one_sub_inv_le_log_of_pos h1
    have hiden : 1 - (1 - u)⁻¹ = -u / (1 - u) := by
      field_simp
      ring
    rwa [hiden] at h
  have hinv : (1 - u)⁻¹ ≤ 1 + 2 * u := by
    rw [inv_le_iff_one_le_mul₀ h1]
    nlinarith
  have hdiv : u / (1 - u) ≤ u + 2 * u ^ 2 := by
    rw [div_eq_mul_inv]
    calc u * (1 - u)⁻¹ ≤ u * (1 + 2 * u) := mul_le_mul_of_nonneg_left hinv hu0.le
      _ = u + 2 * u ^ 2 := by ring
  have hneg : -Real.log (1 - u) ≤ u / (1 - u) := by
    have h2 := neg_le_neg hlog
    rw [neg_div, neg_neg] at h2
    exact h2
  exact hneg.trans hdiv

/-- The strengthened telescoping bound for the inverse-square tail: the partial
sum of `1/(n+1)²` over `range z` is at most `2 − 1/z` for `z ≥ 1`. The slack is
what makes the induction close. -/
theorem sum_range_inv_sq_succ_le (z : ℕ) (hz : 1 ≤ z) :
    ∑ n ∈ Finset.range z, (1 / ((n : ℝ) + 1)) ^ 2 ≤ 2 - 1 / (z : ℝ) := by
  induction z, hz using Nat.le_induction with
  | base =>
    rw [Finset.sum_range_one]
    norm_num
  | succ z hz ih =>
    rw [Finset.sum_range_succ]
    have hzc : ((z + 1 : ℕ) : ℝ) = (z : ℝ) + 1 := by simp
    rw [hzc]
    have hz1 : (0 : ℝ) < z := by exact_mod_cast hz
    have hz1' : (0 : ℝ) < (z : ℝ) + 1 := by positivity
    have hstep : (1 / ((z : ℝ) + 1)) ^ 2 ≤ 1 / (z : ℝ) - 1 / ((z : ℝ) + 1) := by
      have h2 : 1 / (z : ℝ) - 1 / ((z : ℝ) + 1) = 1 / ((z : ℝ) * ((z : ℝ) + 1)) := by
        field_simp
        ring
      rw [h2, one_div_pow]
      apply one_div_le_one_div_of_le (mul_pos hz1 hz1')
      nlinarith [hz1]
    calc ∑ n ∈ Finset.range z, (1 / ((n : ℝ) + 1)) ^ 2 + (1 / ((z : ℝ) + 1)) ^ 2
        ≤ (2 - 1 / (z : ℝ)) + (1 / (z : ℝ) - 1 / ((z : ℝ) + 1)) :=
          add_le_add ih hstep
      _ = 2 - 1 / ((z : ℝ) + 1) := by ring

/-- The inverse-square sum over primes up to `z` is uniformly bounded — the
convergent correction in the product analysis. Elementary telescoping only. -/
theorem sum_primesLE_inv_sq_le_two (z : ℕ) :
    ∑ p ∈ Nat.primesLE z, (1 / (p : ℝ)) ^ 2 ≤ 2 := by
  have hsub : Nat.primesLE z ⊆ Finset.Ico 2 (z + 1) := by
    intro p hp
    rw [Nat.mem_primesLE] at hp
    exact Finset.mem_Ico.mpr ⟨hp.2.two_le, Nat.lt_succ_of_le hp.1⟩
  have h1 : ∑ p ∈ Nat.primesLE z, (1 / (p : ℝ)) ^ 2 ≤
      ∑ n ∈ Finset.Ico 2 (z + 1), (1 / (n : ℝ)) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have h2 : ∑ n ∈ Finset.Ico 2 (z + 1), (1 / (n : ℝ)) ^ 2 =
      ∑ i ∈ Finset.range (z + 1 - 2), (1 / ((2 + i : ℕ) : ℝ)) ^ 2 :=
    Finset.sum_Ico_eq_sum_range _ _ _
  have h3 : ∑ i ∈ Finset.range (z + 1 - 2), (1 / ((2 + i : ℕ) : ℝ)) ^ 2 ≤
      ∑ i ∈ Finset.range (z + 1 - 2), (1 / ((i : ℝ) + 1)) ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hbase : 1 / ((2 + i : ℕ) : ℝ) ≤ 1 / ((i : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have hcast : ((2 + i : ℕ) : ℝ) = 2 + (i : ℝ) := by simp
      rw [hcast]
      linarith
    exact pow_le_pow_left₀ (by positivity) hbase 2
  have hz1 : 1 ≤ z + 1 := Nat.le_add_left 1 z
  have hmono : Finset.range (z + 1 - 2) ⊆ Finset.range (z + 1) := by
    intro i hi
    exact Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le (by omega))
  have h4 : ∑ i ∈ Finset.range (z + 1 - 2), (1 / ((i : ℝ) + 1)) ^ 2 ≤
      ∑ i ∈ Finset.range (z + 1), (1 / ((i : ℝ) + 1)) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hmono fun _ _ _ => by positivity
  have h5 := sum_range_inv_sq_succ_le (z + 1) hz1
  calc ∑ p ∈ Nat.primesLE z, (1 / (p : ℝ)) ^ 2
      ≤ ∑ n ∈ Finset.Ico 2 (z + 1), (1 / (n : ℝ)) ^ 2 := h1
    _ = ∑ i ∈ Finset.range (z + 1 - 2), (1 / ((2 + i : ℕ) : ℝ)) ^ 2 := h2
    _ ≤ ∑ i ∈ Finset.range (z + 1 - 2), (1 / ((i : ℝ) + 1)) ^ 2 := h3
    _ ≤ ∑ i ∈ Finset.range (z + 1), (1 / ((i : ℝ) + 1)) ^ 2 := h4
    _ ≤ 2 - 1 / ((z + 1 : ℕ) : ℝ) := h5
    _ ≤ 2 := by
        have hpos : (0 : ℝ) ≤ 1 / ((z + 1 : ℕ) : ℝ) := by positivity
        linarith

/-- Each Euler factor is positive: the prime density is strictly below one. -/
theorem one_sub_sgNu_pos_of_prime {p : ℕ} (hp : p.Prime) : 0 < 1 - sgNu p :=
  sub_pos.mpr (sgNu_lt_one_of_prime hp)

/-- The Euler product is positive. -/
theorem sgEulerProduct_pos (z : ℕ) : 0 < sgEulerProduct z := by
  unfold sgEulerProduct
  exact Finset.prod_pos fun p hp =>
    one_sub_sgNu_pos_of_prime (Nat.mem_primesLE.mp hp).2

/-- The per-prime logarithm bound, uniform over all primes: the linear term
`2/p` carries the dimension, the quadratic `8/p²` is summable, and the prime
`3` — the only one where the quadratic comparison fails — is absorbed into a
constant. -/
theorem neg_log_one_sub_sgNu_le {p : ℕ} (hp : p.Prime) :
    -Real.log (1 - sgNu p) ≤
      2 / p + 8 / (p : ℝ) ^ 2 + Real.log 3 * (if p = 3 then (1 : ℝ) else 0) := by
  split_ifs with hp3
  · subst hp3
    have hnu : sgNu 3 = (2 : ℝ) / 3 := by
      rw [sgNu_apply_prime hp]
      norm_num
    rw [hnu]
    have h13 : (1 : ℝ) - 2 / 3 = (3 : ℝ)⁻¹ := by norm_num
    rw [h13, Real.log_inv, neg_neg, mul_one]
    have hlog3 : (0 : ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    linarith
  · have hu0 : 0 < sgNu p := sgNu_pos_of_prime hp
    have hu : sgNu p ≤ 1 / 2 := by
      rw [sgNu_apply_prime hp]
      split_ifs with hp2
      · subst hp2
        norm_num
      · have hp4 : 4 ≤ p := by
          have h2 := hp.two_le
          omega
        have hppos : (0 : ℝ) < p := by exact_mod_cast hp.pos
        have hp4r : (4 : ℝ) ≤ p := by exact_mod_cast hp4
        calc (2 : ℝ) / p ≤ 2 / 4 :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp4r
          _ = 1 / 2 := by norm_num
    have hmain := neg_log_one_sub_le_add_two_sq hu0 hu
    have hle1 : sgNu p ≤ 2 / p := sgNu_le_two_div hp
    have hsq : (sgNu p) ^ 2 ≤ (2 / p : ℝ) ^ 2 :=
      pow_le_pow_left₀ hu0.le hle1 2
    rw [mul_zero, add_zero]
    calc -Real.log (1 - sgNu p) ≤ sgNu p + 2 * (sgNu p) ^ 2 := hmain
      _ ≤ 2 / p + 2 * (2 / p : ℝ) ^ 2 := by
          have hsq2 := mul_le_mul_of_nonneg_left hsq (by norm_num : (0:ℝ) ≤ 2)
          linarith
      _ = 2 / p + 8 / (p : ℝ) ^ 2 := by ring

/-- **The product logarithm bound** (`docs/sg_brun_sieve.md` §2.4 item 2): the
negative logarithm of the Euler product is at most `16·log log z` up to an
explicit constant. The exponent `16` — not the literature's `2` — is forced by
the constant `8` in the project's explicit prime-reciprocal input; the
dimension-2 coefficient is exactly the `2` in `2·Σ 1/p`. -/
theorem neg_log_sgEulerProduct_le {z : ℕ} (hz : 3 ≤ z) :
    -Real.log (sgEulerProduct z) ≤
      16 * Real.log (Real.log z) + 56 + Real.log 3 := by
  have hfac : ∀ p ∈ Nat.primesLE z, (1 - sgNu p) ≠ 0 := by
    intro p hp
    exact (one_sub_sgNu_pos_of_prime (Nat.mem_primesLE.mp hp).2).ne'
  have hlogprod : Real.log (sgEulerProduct z) =
      ∑ p ∈ Nat.primesLE z, Real.log (1 - sgNu p) := Real.log_prod hfac
  have hneg : -Real.log (sgEulerProduct z) =
      ∑ p ∈ Nat.primesLE z, -Real.log (1 - sgNu p) := by
    rw [hlogprod, ← Finset.sum_neg_distrib]
  have hterm : ∑ p ∈ Nat.primesLE z, -Real.log (1 - sgNu p) ≤
      ∑ p ∈ Nat.primesLE z,
        (2 / p + 8 / (p : ℝ) ^ 2 + Real.log 3 * (if p = 3 then (1 : ℝ) else 0)) :=
    Finset.sum_le_sum fun p hp => neg_log_one_sub_sgNu_le (Nat.mem_primesLE.mp hp).2
  have hsplit : ∑ p ∈ Nat.primesLE z,
        (2 / p + 8 / (p : ℝ) ^ 2 + Real.log 3 * (if p = 3 then (1 : ℝ) else 0)) =
      2 * (∑ p ∈ Nat.primesLE z, (1 : ℝ) / p) +
        8 * (∑ p ∈ Nat.primesLE z, (1 / (p : ℝ)) ^ 2) +
        Real.log 3 * (∑ p ∈ Nat.primesLE z, if p = 3 then (1 : ℝ) else 0) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have e1 : ∑ p ∈ Nat.primesLE z, (2 : ℝ) / p = 2 * ∑ p ∈ Nat.primesLE z, (1 : ℝ) / p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    have e2 : ∑ p ∈ Nat.primesLE z, 8 / (p : ℝ) ^ 2 =
        8 * ∑ p ∈ Nat.primesLE z, (1 / (p : ℝ)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    have e3 : ∑ p ∈ Nat.primesLE z, Real.log 3 * (if p = 3 then (1 : ℝ) else 0) =
        Real.log 3 * ∑ p ∈ Nat.primesLE z, (if p = 3 then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]
    rw [e1, e2, e3]
  have hrecip := sum_primesLE_reciprocal_le hz
  have hsq := sum_primesLE_inv_sq_le_two z
  have hif : (∑ p ∈ Nat.primesLE z, if p = 3 then (1 : ℝ) else 0) ≤ 1 := by
    rw [Finset.sum_ite_eq' (Nat.primesLE z) 3 (fun _ => (1 : ℝ))]
    split_ifs <;> norm_num
  have hlog3nn : (0 : ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  rw [hneg]
  calc ∑ p ∈ Nat.primesLE z, -Real.log (1 - sgNu p)
      ≤ ∑ p ∈ Nat.primesLE z,
          (2 / p + 8 / (p : ℝ) ^ 2 + Real.log 3 * (if p = 3 then (1 : ℝ) else 0)) := hterm
    _ = 2 * (∑ p ∈ Nat.primesLE z, (1 : ℝ) / p) +
          8 * (∑ p ∈ Nat.primesLE z, (1 / (p : ℝ)) ^ 2) +
          Real.log 3 * (∑ p ∈ Nat.primesLE z, if p = 3 then (1 : ℝ) else 0) := hsplit
    _ ≤ 2 * (8 * Real.log (Real.log z) + 20) + 8 * 2 + Real.log 3 * 1 := by
        have hm : Real.log 3 * (∑ p ∈ Nat.primesLE z, if p = 3 then (1 : ℝ) else 0) ≤
            Real.log 3 * 1 :=
          mul_le_mul_of_nonneg_left hif hlog3nn
        linarith
    _ = 16 * Real.log (Real.log z) + 56 + Real.log 3 := by ring

/-- **The Euler product lower bound** (`docs/sg_brun_sieve.md` §2.4 item 2), in
exponential form: `V(z) ≥ exp(−(16·log log z + 56 + log 3))`. The conversion
to power form happens once, at the endpoint layer. -/
theorem sgEulerProduct_ge_exp_neg {z : ℕ} (hz : 3 ≤ z) :
    Real.exp (-(16 * Real.log (Real.log z) + 56 + Real.log 3)) ≤ sgEulerProduct z := by
  have hV := sgEulerProduct_pos z
  have hle := neg_log_sgEulerProduct_le hz
  conv_rhs => rw [← Real.exp_log hV]
  exact Real.exp_le_exp.mpr (by linarith)

end PsiQ2
