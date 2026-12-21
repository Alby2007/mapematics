import Mathlib
import PsiQ2.SophieGermain.LowerBound.CoprimeReduction

/-!
# The divisor arithmetic inputs (Brief 54, Workstream 2)

This file proves the divisor-sum estimates consumed by the assembly of the
coprime large sieve part 1, each row of the consumption table of
`docs/sg_character_large_sieve.md` §10.3 as a standalone theorem, with the
consumption site named in the docstring. Everything is unconditional
elementary divisor-sum manipulation with explicit constants; there is no
analytic input anywhere. Nothing in this file is a distribution estimate,
nothing here is about primes in arithmetic progressions, and no large sieve
statement is proved or approached in this file — the consumption is
downstream, in the assembly workstream.

The rows of the consumption table:

- `tau_mul_le` — row L7: divisor-count submultiplicativity.
- `totient_super_multiplicative` (mathlib) — row L3, consumed directly.
- `harmonic_step`, `sum_inv_le_one_add_log` — the elementary harmonic
  comparison feeding rows L2/L4/L6.
- `telescope_inv_mul_sub_one` — the telescoping sum behind the Euler-product
  majorization constant of rows L1/L2.
- `real_div_totient_eq_sum_sq_moebius_div_totient` — the divisor expansion
  `r/φ(r) = Σ_{k|r} μ²(k)/φ(k)`, the linchpin of rows L1/L2/L6.
-/

namespace PsiQ2

open Nat Real Finset ArithmeticFunction

/-- **The telescoping sum** `Σ_{n=2}^{R} 1/(n(n−1)) = 1 − 1/R` — exact.
Consumption site: the Euler-product majorization constant of rows L1/L2,
whose exponent sum is bounded by this telescoping series. -/
theorem telescope_inv_mul_sub_one (R : ℕ) (hR : 2 ≤ R) :
    ∑ n ∈ Finset.Icc 2 R, (1 : ℝ) / (n * (n - 1) : ℝ) = 1 - 1 / (R : ℝ) := by
  induction R, hR using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ k + 1), ih]
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hcast3 : (↑k + 1 - 1 : ℝ) = ↑k := by ring
    push_cast
    rw [hcast3]
    field_simp
    ring

/-- **The harmonic step**: `1/m ≤ log m − log(m−1)` for `m ≥ 2`, from
`log(1 − x) ≤ −x` at `x = 1/m`. Consumption site: the harmonic comparison
of rows L2/L4/L6. -/
theorem harmonic_step (m : ℕ) (hm : 2 ≤ m) :
    (1 : ℝ) / m ≤ Real.log m - Real.log ((m - 1 : ℕ) : ℝ) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
    have : 1 ≤ m - 1 := by omega
    exact_mod_cast this
  have h1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hdiv : ((m - 1 : ℕ) : ℝ) / (m : ℝ) = 1 - 1 / (m : ℝ) := by
    rw [h1]
    field_simp
  have hlog : Real.log (((m - 1 : ℕ) : ℝ) / (m : ℝ)) =
      Real.log ((m - 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
    rw [Real.log_div (by positivity) (by positivity)]
  have hle : Real.log (1 - 1 / (m : ℝ)) ≤ -(1 / (m : ℝ)) := by
    have hpos : (0 : ℝ) < 1 - 1 / (m : ℝ) := by
      rw [← hdiv]
      positivity
    have hsub := Real.log_le_sub_one_of_pos hpos
    have hsim : (1 : ℝ) - 1 / (m : ℝ) - 1 = -(1 / (m : ℝ)) := by ring
    rw [hsim] at hsub
    exact hsub
  rw [← hdiv, hlog] at hle
  linarith

/-- **The harmonic comparison** `Σ_{m=1}^{N} 1/m ≤ 1 + log N` — elementary,
no integral input. Consumption site: rows L2/L4/L6, wherever the harmonic
sum appears after divisor swaps. -/
theorem sum_inv_le_one_add_log (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / m ≤ 1 + Real.log N := by
  rcases Nat.eq_zero_or_pos N with (rfl | hN)
  · simp
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
        Real.log ((k + 1 : ℕ) : ℝ) - Real.log ((k : ℕ) : ℝ) := by
      have h := harmonic_step (k + 1) (by omega)
      have hkm1 : (k + 1 : ℕ) - 1 = k := by omega
      rw [hkm1] at h
      exact h
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    calc ∑ m ∈ Finset.Icc 1 k, (1 : ℝ) / m + (1 : ℝ) / ((k + 1 : ℕ) : ℝ)
        ≤ (1 + Real.log ((k : ℕ) : ℝ)) +
            (Real.log ((k + 1 : ℕ) : ℝ) - Real.log ((k : ℕ) : ℝ)) :=
          add_le_add ih hstep
      _ = 1 + Real.log ((k + 1 : ℕ) : ℝ) := by ring

/-- **Divisor-count submultiplicativity** `τ(mn) ≤ τ(m)τ(n)` — row L7 of the
consumption table, consumed wherever the weight `τ(dr)` is split as
`τ(d)τ(r)` in the assembly rearrangement. Proof: the prime-factorization
product formula for the divisor count, extended over the union of supports,
with the pointwise `(a+b+1) ≤ (a+1)(b+1)`. -/
theorem tau_mul_le (m n : ℕ) :
    #(m * n).divisors ≤ #m.divisors * #n.divisors := by
  rcases eq_or_ne m 0 with (rfl | hm)
  · simp
  rcases eq_or_ne n 0 with (rfl | hn)
  · simp
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  rw [Nat.card_divisors hmn, Nat.card_divisors hm, Nat.card_divisors hn,
    Nat.primeFactors_mul hm hn]
  set U := m.primeFactors ∪ n.primeFactors with hU
  have hfac : ∀ x : ℕ, (m * n).factorization x = m.factorization x + n.factorization x := by
    intro x
    rw [Nat.factorization_mul hm hn]
    rfl
  have hconv : ∏ x ∈ U, ((m * n).factorization x + 1) =
      ∏ x ∈ U, (m.factorization x + n.factorization x + 1) := by
    apply Finset.prod_congr rfl
    intro x hx
    rw [hfac]
  rw [hconv]
  have hnotpm : ∀ x ∈ U, x ∉ m.primeFactors → m.factorization x = 0 := by
    intro x hxU hxnot
    have hxp : x ∈ n.primeFactors := by
      rw [Finset.mem_union] at hxU
      rcases hxU with h | h
      · exact absurd h hxnot
      · exact h
    have hxprime : x.Prime := Nat.prime_of_mem_primeFactors hxp
    by_contra hcon
    push Not at hcon
    have hdvd : x ∣ m := Nat.dvd_of_factorization_pos hcon
    exact hxnot (Nat.mem_primeFactors.mpr ⟨hxprime, hdvd, hm⟩)
  have hext1 : ∏ x ∈ U, (m.factorization x + 1) =
      ∏ x ∈ m.primeFactors, (m.factorization x + 1) := by
    symm
    apply Finset.prod_subset (Finset.subset_union_left)
    intro x hxU hxnot
    rw [hnotpm x hxU hxnot]
    omega
  have hnotpn : ∀ x ∈ U, x ∉ n.primeFactors → n.factorization x = 0 := by
    intro x hxU hxnot
    have hxp : x ∈ m.primeFactors := by
      rw [Finset.mem_union] at hxU
      rcases hxU with h | h
      · exact h
      · exact absurd h hxnot
    have hxprime : x.Prime := Nat.prime_of_mem_primeFactors hxp
    by_contra hcon
    push Not at hcon
    have hdvd : x ∣ n := Nat.dvd_of_factorization_pos hcon
    exact hxnot (Nat.mem_primeFactors.mpr ⟨hxprime, hdvd, hn⟩)
  have hext2 : ∏ x ∈ U, (n.factorization x + 1) =
      ∏ x ∈ n.primeFactors, (n.factorization x + 1) := by
    symm
    apply Finset.prod_subset (Finset.subset_union_right)
    intro x hxU hxnot
    rw [hnotpn x hxU hxnot]
    omega
  calc ∏ x ∈ U, (m.factorization x + n.factorization x + 1)
      ≤ ∏ x ∈ U, ((m.factorization x + 1) * (n.factorization x + 1)) := by
        apply Finset.prod_le_prod
        intro x hx
        have ha : m.factorization x + 1 ≥ 1 := by omega
        have hb : n.factorization x + 1 ≥ 1 := by omega
        nlinarith [ha, hb]
    _ = (∏ x ∈ U, (m.factorization x + 1)) * ∏ x ∈ U, (n.factorization x + 1) := by
        rw [Finset.prod_mul_distrib]
    _ = (∏ x ∈ m.primeFactors, (m.factorization x + 1)) *
          ∏ x ∈ n.primeFactors, (n.factorization x + 1) := by
        rw [hext1, hext2]

/-- **The Euler product for `r/φ(r)`** in ℚ — the first half of the divisor
expansion, direct from mathlib's `totient_eq_mul_prod_factors`. Consumption
site: rows L1/L2/L6. -/
theorem rat_div_totient_eq_prod (r : ℕ) (hr : r ≠ 0) :
    (r : ℚ) / (Nat.totient r : ℚ) =
      ∏ p ∈ r.primeFactors, (1 + ((p : ℚ) - 1)⁻¹) := by
  have htot := Nat.totient_eq_mul_prod_factors r
  have hrQ : (r : ℚ) ≠ 0 := by exact_mod_cast hr
  have hfi : ∀ p ∈ r.primeFactors, (1 : ℚ) - (p : ℚ)⁻¹ ≠ 0 := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    have hpQ : (2 : ℚ) ≤ p := by exact_mod_cast hp2
    have hinv : (p : ℚ)⁻¹ ≤ (2 : ℚ)⁻¹ := inv_anti₀ (by positivity) hpQ
    have hlt : (p : ℚ)⁻¹ < 1 := by
      have h2 : (2 : ℚ)⁻¹ = 1 / 2 := by norm_num
      linarith
    exact (sub_pos.mpr hlt).ne'
  have hprod_ne : ∏ p ∈ r.primeFactors, (1 - (p : ℚ)⁻¹) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hfi
  have key : (r : ℚ) / (Nat.totient r : ℚ) =
      (∏ p ∈ r.primeFactors, (1 - (p : ℚ)⁻¹))⁻¹ := by
    rw [htot]
    field_simp
  rw [key, ← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  have hpQ : (2 : ℚ) ≤ p := by exact_mod_cast hp2
  have hp10 : ((p : ℚ) - 1) ≠ 0 := by
    have : (1 : ℚ) < p := by linarith
    positivity
  field_simp
  ring

/-- **The totient of a product of distinct primes**, in ℚ. Consumption site:
the powerset terms of the divisor expansion. -/
theorem totient_prod_primes (t : Finset ℕ) (ht : ∀ p ∈ t, Nat.Prime p) :
    (Nat.totient (∏ p ∈ t, p) : ℚ) = ∏ p ∈ t, ((p : ℚ) - 1) := by
  have htot := Nat.totient_eq_mul_prod_factors (∏ p ∈ t, p)
  rw [Nat.primeFactors_prod ht] at htot
  rw [htot]
  push_cast
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp0 : (p : ℚ) ≠ 0 := by
    have h2 := (ht p hp).two_le
    have h2q : (2 : ℚ) ≤ p := by exact_mod_cast h2
    positivity
  field_simp

/-- **The powerset-term identity**: the product of `1/(p−1)` over a set of
primes is the reciprocal totient of their product. -/
theorem powerset_term_eq_inv_totient (t : Finset ℕ) (ht : ∀ p ∈ t, Nat.Prime p) :
    ∏ p ∈ t, ((p : ℚ) - 1)⁻¹ = ((Nat.totient (∏ p ∈ t, p) : ℚ))⁻¹ := by
  rw [Finset.prod_inv_distrib]
  congr 1
  exact (totient_prod_primes t ht).symm

/-- **The normalized-factors/prime-factors bridge.** -/
theorem normalizedFactors_toFinset_eq_primeFactors (n : ℕ) :
    (UniqueFactorizationMonoid.normalizedFactors n).toFinset = n.primeFactors := by
  rw [Nat.factors_eq]
  rfl

/-- **The Möbius-square conversion**: the μ²-weighted divisor sum is the
squarefree divisor sum, since `μ²` is the squarefreeness indicator.
Consumption site: the last step of the divisor expansion. -/
theorem moebius_sq_sum_eq_sum_squarefree (r : ℕ) :
    ∑ k ∈ r.divisors, (((ArithmeticFunction.moebius k : ℤ) : ℚ)) ^ 2 / (Nat.totient k : ℚ) =
      ∑ k ∈ r.divisors.filter (fun d => Squarefree d), (1 : ℚ) / (Nat.totient k : ℚ) := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k hk
  have hmsq : (((ArithmeticFunction.moebius k : ℤ) : ℚ)) ^ 2 =
      if Squarefree k then (1 : ℚ) else 0 := by
    have h2 : (((ArithmeticFunction.moebius k : ℤ) : ℚ)) ^ 2 =
        (((ArithmeticFunction.moebius k) ^ 2 : ℤ) : ℚ) := by
      push_cast
      ring
    rw [h2, ArithmeticFunction.moebius_sq]
    split_ifs <;> simp
  rw [hmsq]
  by_cases hsf : Squarefree k <;> simp [hsf]

/-- **The divisor expansion** `r/φ(r) = Σ_{k|r} μ²(k)/φ(k)` in ℚ — the
linchpin identity of rows L1/L2/L6. Proof chain: Euler product, the
powerset expansion of `∏(1+x)`, the prime-product totient evaluation, the
squarefree-divisor reindexing, and the μ² conversion. Everything finite
multiplicative algebra. -/
theorem rat_div_totient_eq_sum_sq_moebius_div_totient (r : ℕ) (hr : r ≠ 0) :
    (r : ℚ) / (Nat.totient r : ℚ) =
      ∑ k ∈ r.divisors, (((ArithmeticFunction.moebius k : ℤ) : ℚ)) ^ 2 / (Nat.totient k : ℚ) := by
  rw [moebius_sq_sum_eq_sum_squarefree]
  have hexpand : ∏ p ∈ r.primeFactors, (1 + ((p : ℚ) - 1)⁻¹) =
      ∑ t ∈ r.primeFactors.powerset, ∏ p ∈ t, ((p : ℚ) - 1)⁻¹ :=
    Finset.prod_one_add r.primeFactors
  rw [rat_div_totient_eq_prod r hr, hexpand]
  have hterms : ∀ t ∈ r.primeFactors.powerset,
      ∏ p ∈ t, ((p : ℚ) - 1)⁻¹ = ((Nat.totient (∏ p ∈ t, p) : ℚ))⁻¹ := by
    intro t ht
    rw [Finset.mem_powerset] at ht
    exact powerset_term_eq_inv_totient t (fun p hp => Nat.prime_of_mem_primeFactors (ht hp))
  rw [Finset.sum_congr rfl hterms]
  have hsf := sum_divisors_filter_squarefree hr (f := fun d => ((Nat.totient d : ℚ))⁻¹)
  rw [normalizedFactors_toFinset_eq_primeFactors] at hsf
  simp only [one_div]
  rw [hsf]
  apply Finset.sum_congr rfl
  intro t ht
  simp
