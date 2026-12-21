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

/-- **Divisors as a divisibility filter of the range.** Consumption site:
the divisor-multiple swap behind rows L1/L2. -/
theorem divisors_eq_filter_icc (R r : ℕ) (hr : r ∈ Finset.Icc 1 R) :
    r.divisors = (Finset.Icc 1 R).filter (fun k => k ∣ r) := by
  rw [Finset.mem_Icc] at hr
  ext k
  rw [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · intro h
    exact ⟨⟨Nat.pos_of_dvd_of_pos h.1 (by omega : 0 < r),
      Nat.le_of_dvd (by omega : 0 < r) h.1 |>.trans hr.2⟩, h.1⟩
  · intro h
    exact ⟨h.2, by omega⟩

/-- **The divisor-multiple swap**: summing a divisor sum over `r ≤ R`
reindexes to multiples, counted exactly. Consumption site: rows L1/L2 —
the order-of-summation swap after the divisor expansion. -/
theorem sum_icc_sum_divisors_swap (R : ℕ) (f : ℕ → ℝ) :
    ∑ r ∈ Finset.Icc 1 R, ∑ k ∈ r.divisors, f k =
      ∑ k ∈ Finset.Icc 1 R, f k * (R / k : ℕ) := by
  classical
  have step1 : ∑ r ∈ Finset.Icc 1 R, ∑ k ∈ r.divisors, f k =
      ∑ r ∈ Finset.Icc 1 R, ∑ k ∈ (Finset.Icc 1 R).filter (fun k => k ∣ r), f k := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [divisors_eq_filter_icc R r hr]
  rw [step1]
  have step2 : ∀ r : ℕ, ∑ k ∈ (Finset.Icc 1 R).filter (fun k => k ∣ r), f k =
      ∑ k ∈ Finset.Icc 1 R, (if k ∣ r then f k else 0) := by
    intro r
    rw [Finset.sum_filter]
  rw [Finset.sum_congr rfl (fun r _ => step2 r), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  have hinner : ∑ r ∈ Finset.Icc 1 R, (if k ∣ r then f k else 0) =
      f k * ((Finset.Icc 1 R).filter (fun r => k ∣ r)).card := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hinner]
  rw [Finset.mem_Icc] at hk
  have hcount : ((Finset.Icc 1 R).filter (fun r => k ∣ r)).card = R / k := by
    have hIcc : Finset.Icc 1 R = Finset.Ioc 0 R := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_Ioc]
      omega
    rw [hIcc, Ioc_filter_dvd_card_eq_div]
  rw [hcount]

/-- **The divisor expansion in ℝ** — cast of the rational identity.
Consumption site: rows L1/L2/L6. -/
theorem real_div_totient_eq_sum_sq_moebius (r : ℕ) (hr : r ≠ 0) :
    (r : ℝ) / (Nat.totient r : ℝ) =
      ∑ k ∈ r.divisors, (((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 / (Nat.totient k : ℝ) := by
  have h := rat_div_totient_eq_sum_sq_moebius_div_totient r hr
  have h2 : ((r : ℚ) / (Nat.totient r : ℚ) : ℝ) =
      ((∑ k ∈ r.divisors, (((ArithmeticFunction.moebius k : ℤ) : ℚ)) ^ 2 /
        (Nat.totient k : ℚ) : ℚ) : ℝ) := by
    exact_mod_cast congrArg (fun x : ℚ => (x : ℝ)) h
  push_cast at h2 ⊢
  exact h2

/-- Nonnegativity of the prime-weight terms `1/(p(p−1))` for every
natural `p` — the denominators at `p ∈ {0, 1}` vanish, making the
division zero. Consumption site: the Euler-product comparisons. -/
theorem one_div_nat_mul_sub_one_nonneg (p : ℕ) :
    (0 : ℝ) ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  by_cases hp : p ≤ 1
  · interval_cases p <;> norm_num
  · have hp2 : 2 ≤ p := by omega
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have hpos : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
    exact div_nonneg zero_le_one hpos.le

/-- **The product-exponential comparison** `∏(1+xᵢ) ≤ exp(Σxᵢ)` for
nonnegative `x` — from `1 + x ≤ exp x` pointwise. Consumption site: the
Euler-product majorization constant of rows L1/L2. -/
theorem prod_one_add_le_exp_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∏ i ∈ s, (1 + f i) ≤ Real.exp (∑ i ∈ s, f i) := by
  rw [Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun i hi => by linarith [hf i hi])
  intro i hi
  have h := Real.add_one_le_exp (f i)
  linarith

/-- **The squarefree-term identity**: for squarefree `k`,
`1/(k·φ(k)) = ∏_{p|k} 1/(p(p−1))` in ℝ. Consumption site: the termwise
identification inside the Euler-product domination of rows L1/L2. -/
theorem squarefree_inv_mul_totient (k : ℕ) (hk : Squarefree k) (_hk0 : k ≠ 0) :
    (1 : ℝ) / (k * (Nat.totient k : ℝ)) =
      ∏ p ∈ k.primeFactors, (1 : ℝ) / (p * (p - 1 : ℝ)) := by
  have hprod : ∏ p ∈ k.primeFactors, p = k := Nat.prod_primeFactors_of_squarefree hk
  have htQ := totient_prod_primes k.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have htR : (Nat.totient (∏ p ∈ k.primeFactors, p) : ℝ) = ∏ p ∈ k.primeFactors, ((p : ℝ) - 1) := by
    have h2 : ((Nat.totient (∏ p ∈ k.primeFactors, p) : ℚ) : ℝ) =
        ((∏ p ∈ k.primeFactors, ((p : ℚ) - 1) : ℚ) : ℝ) := by
      exact_mod_cast congrArg (fun x : ℚ => (x : ℝ)) htQ
    push_cast at h2 ⊢
    exact h2
  conv_lhs => rw [← hprod, htR]
  push_cast
  simp only [one_div]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]

/-- **The Euler-product domination**: the μ²-weighted reciprocal sum is
bounded by the finite Euler product. Consumption site: rows L1/L2 — the
majorization producing the constant `e`. -/
theorem sum_sq_moebius_div_le_euler_prod (R : ℕ) :
    ∑ k ∈ Finset.Icc 1 R, (((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 /
        (k * (Nat.totient k : ℝ)) ≤
      ∏ p ∈ (Finset.Icc 2 R).filter Nat.Prime, (1 + 1 / (p * (p - 1 : ℝ))) := by
  classical
  rw [Finset.prod_one_add]
  -- LHS as a sum over squarefree k
  have hconv : ∀ k ∈ Finset.Icc 1 R,
      (((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 / (k * (Nat.totient k : ℝ)) =
        if Squarefree k then (1 : ℝ) / (k * (Nat.totient k : ℝ)) else 0 := by
    intro k hk
    have hmsq : (((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 =
        if Squarefree k then (1 : ℝ) else 0 := by
      have h2 : (((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 =
          (((ArithmeticFunction.moebius k) ^ 2 : ℤ) : ℝ) := by
        push_cast
        ring
      rw [h2, ArithmeticFunction.moebius_sq]
      split_ifs <;> simp
    rw [hmsq]
    by_cases hsf : Squarefree k <;> simp [hsf]
  rw [Finset.sum_congr rfl hconv, ← Finset.sum_filter]
  -- match terms and inject into the powerset sum
  have hterms : ∀ k ∈ (Finset.Icc 1 R).filter (fun k => Squarefree k),
      (1 : ℝ) / (k * (Nat.totient k : ℝ)) =
        ∏ p ∈ k.primeFactors, (1 : ℝ) / (p * (p - 1 : ℝ)) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    exact squarefree_inv_mul_totient k hk.2 (by omega)
  rw [Finset.sum_congr rfl hterms]
  -- rewrite as a sum over the image of primeFactors
  have hinj : Set.InjOn Nat.primeFactors ((Finset.Icc 1 R).filter (fun k => Squarefree k)) := by
    intro k₁ hk₁ k₂ hk₂ h12
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
    have h1 := Nat.prod_primeFactors_of_squarefree hk₁.2
    have h2 := Nat.prod_primeFactors_of_squarefree hk₂.2
    rw [← h1, ← h2, h12]
  have himg : ∑ x ∈ (Finset.Icc 1 R).filter (fun k => Squarefree k),
      ∏ p ∈ x.primeFactors, (1 : ℝ) / (p * (p - 1 : ℝ)) =
        ∑ T ∈ ((Finset.Icc 1 R).filter (fun k => Squarefree k)).image Nat.primeFactors,
          ∏ p ∈ T, (1 : ℝ) / (p * (p - 1 : ℝ)) := by
    rw [Finset.sum_image hinj]
  rw [himg]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro T hT
    rw [Finset.mem_image] at hT
    rcases hT with ⟨k, hk, rfl⟩
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    rw [Finset.mem_powerset]
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    refine ⟨⟨hpp.two_le, ?_⟩, hpp⟩
    have hpdvd : p ∣ k := by
      have := Nat.mem_primeFactors.mp hp
      exact this.2.1
    have hle : p ≤ k := Nat.le_of_dvd (by omega) hpdvd
    exact hle.trans hk.1.2
  · intro T hT hnin
    apply Finset.prod_nonneg
    intro p hp
    exact one_div_nat_mul_sub_one_nonneg p

/-- **The prime reciprocal squarefree sum is at most 1** — the primes are a
subcollection of `Icc 2 R`, and the full sum telescopes. Consumption site:
the exponent bound of the majorization constant in rows L1/L2. -/
theorem sum_prime_inv_mul_sub_one_le_one (R : ℕ) (hR : 2 ≤ R) :
    ∑ p ∈ (Finset.Icc 2 R).filter Nat.Prime, (1 : ℝ) / (p * (p - 1 : ℝ)) ≤ 1 := by
  have hsub : (Finset.Icc 2 R).filter Nat.Prime ⊆ Finset.Icc 2 R := Finset.filter_subset _ _
  calc ∑ p ∈ (Finset.Icc 2 R).filter Nat.Prime, (1 : ℝ) / (p * (p - 1 : ℝ))
      ≤ ∑ n ∈ Finset.Icc 2 R, (1 : ℝ) / (n * (n - 1 : ℝ)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro n hn hnin
        exact one_div_nat_mul_sub_one_nonneg n
    _ = 1 - 1 / (R : ℝ) := telescope_inv_mul_sub_one R hR
    _ ≤ 1 := by
        have : (0 : ℝ) ≤ 1 / (R : ℝ) := by positivity
        linarith

/-- **Row L1 of the consumption table**: `Σ_{r≤R} r/φ(r) ≤ e·R` with the
constant exactly Euler's number. Unconditional elementary divisor-sum
manipulation: the divisor expansion, the divisor-multiple swap, the
Euler-product domination, and the telescoping exponent bound. No analytic
input. Consumption site: the assembly of the coprime large sieve part 1,
where this absorbs the `r/φ(r)` bookkeeping weights. -/
theorem sum_div_totient_le_exp_mul (R : ℕ) :
    ∑ r ∈ Finset.Icc 1 R, (r : ℝ) / (Nat.totient r : ℝ) ≤ Real.exp 1 * R := by
  rcases Nat.eq_zero_or_pos R with (rfl | hR)
  · simp
  by_cases hR1 : R = 1
  · rw [hR1]
    simp
  have hR2 : 2 ≤ R := by omega
  -- step 1: expand each term and swap
  have hexpand : ∀ r ∈ Finset.Icc 1 R, (r : ℝ) / (Nat.totient r : ℝ) =
      ∑ k ∈ r.divisors, (((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 / (Nat.totient k : ℝ) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    exact real_div_totient_eq_sum_sq_moebius r (by omega)
  rw [Finset.sum_congr rfl hexpand,
    sum_icc_sum_divisors_swap R (fun k => (((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 /
      (Nat.totient k : ℝ))]
  -- step 2: bound the count and factor R
  have hbound : ∀ k ∈ Finset.Icc 1 R,
      ((((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 / (Nat.totient k : ℝ)) * (R / k : ℕ) ≤
        R * ((((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 / (k * (Nat.totient k : ℝ))) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk.1
    have hcnt : ((R / k : ℕ) : ℝ) ≤ (R : ℝ) / k := Nat.cast_div_le
    have hnonneg : (0 : ℝ) ≤ (((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 /
        (Nat.totient k : ℝ) := by positivity
    calc ((((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 / (Nat.totient k : ℝ)) * (R / k : ℕ)
        ≤ ((((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 / (Nat.totient k : ℝ)) * ((R : ℝ) / k) := by
          apply mul_le_mul_of_nonneg_left hcnt hnonneg
      _ = R * ((((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 / (k * (Nat.totient k : ℝ))) := by
          field_simp
  calc ∑ k ∈ Finset.Icc 1 R, ((((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 /
        (Nat.totient k : ℝ)) * (R / k : ℕ)
      ≤ ∑ k ∈ Finset.Icc 1 R, R * ((((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 /
          (k * (Nat.totient k : ℝ))) :=
        Finset.sum_le_sum hbound
    _ = R * ∑ k ∈ Finset.Icc 1 R, (((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 /
          (k * (Nat.totient k : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ R * (∏ p ∈ (Finset.Icc 2 R).filter Nat.Prime, (1 + 1 / (p * (p - 1 : ℝ)))) := by
        exact mul_le_mul_of_nonneg_left (sum_sq_moebius_div_le_euler_prod R) (by positivity)
    _ ≤ R * Real.exp (∑ p ∈ (Finset.Icc 2 R).filter Nat.Prime, 1 / (p * (p - 1 : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply prod_one_add_le_exp_sum
        intro p hp
        exact one_div_nat_mul_sub_one_nonneg p
    _ ≤ R * Real.exp 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp_of_le
        exact sum_prime_inv_mul_sub_one_le_one R hR2
    _ = Real.exp 1 * R := by ring

/-- **The two-variable divisor-multiple swap**: the exact reindexing of a
double sum `Σ_{r≤R} Σ_{k|r} F r k` as `Σ_k Σ_{m≤R/k} F (k·m) k`.
Consumption site: row L2, where the weight `1/r` factors as
`(1/k)·(1/m)` under the reindexing. -/
theorem sum_icc_sum_divisors_swap₂ (R : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ r ∈ Finset.Icc 1 R, ∑ k ∈ r.divisors, F r k =
      ∑ k ∈ Finset.Icc 1 R, ∑ m ∈ Finset.Icc 1 (R / k), F (k * m) k := by
  classical
  have step1 : ∑ r ∈ Finset.Icc 1 R, ∑ k ∈ r.divisors, F r k =
      ∑ r ∈ Finset.Icc 1 R, ∑ k ∈ (Finset.Icc 1 R).filter (fun k => k ∣ r), F r k := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [divisors_eq_filter_icc R r hr]
  rw [step1]
  have step2 : ∀ r : ℕ, ∑ k ∈ (Finset.Icc 1 R).filter (fun k => k ∣ r), F r k =
      ∑ k ∈ Finset.Icc 1 R, (if k ∣ r then F r k else 0) := by
    intro r
    rw [Finset.sum_filter]
  rw [Finset.sum_congr rfl (fun r _ => step2 r), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_Icc] at hk
  have himg : (Finset.Icc 1 R).filter (fun r => k ∣ r) =
      (Finset.Icc 1 (R / k)).image (fun m => k * m) := by
    ext r
    rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · intro ⟨hrr, hkd⟩
      rcases hkd with ⟨m, hrm⟩
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with (rfl | hmpos)
        · rw [hrm] at hrr
          simp at hrr
        · exact hmpos
      refine ⟨m, ?_, hrm.symm⟩
      rw [Finset.mem_Icc]
      refine ⟨by omega, ?_⟩
      have hle : k * m ≤ R := by
        rw [← hrm]
        exact hrr.2
      have hkpos : 0 < k := hk.1
      rw [mul_comm k m] at hle
      exact (Nat.le_div_iff_mul_le hkpos).mpr hle
    · intro ⟨m, hm, hr⟩
      subst hr
      rw [Finset.mem_Icc] at hm
      refine ⟨⟨?_, ?_⟩, dvd_mul_right k m⟩
      · have hkpos : 0 < k := hk.1
        have hmpos : 0 < m := hm.1
        exact Nat.mul_pos hkpos hmpos
      · have hkpos : 0 < k := hk.1
        have hmk : m * k ≤ R := (Nat.le_div_iff_mul_le hkpos).mp hm.2
        rw [mul_comm] at hmk
        exact hmk
  have hinner : ∑ r ∈ Finset.Icc 1 R, (if k ∣ r then F r k else 0) =
      ∑ r ∈ (Finset.Icc 1 R).filter (fun r => k ∣ r), F r k := by
    rw [Finset.sum_filter]
  rw [hinner, himg]
  rw [Finset.sum_image]
  intro m₁ _ m₂ _ h
  have hkpos : 0 < k := hk.1
  exact Nat.mul_left_cancel hkpos h

/-- **Row L2 of the consumption table**: `Σ_{r≤R} 1/φ(r) ≤ e(1 + log R)`
with the constant exactly Euler's number. The divisor expansion, the
two-variable swap, the harmonic comparison, and the same Euler-product
majorization as row L1. Consumption site: the assembly of the coprime
large sieve part 1. -/
theorem sum_inv_totient_le_exp_mul_one_add_log (R : ℕ) :
    ∑ r ∈ Finset.Icc 1 R, (1 : ℝ) / (Nat.totient r : ℝ) ≤
      Real.exp 1 * (1 + Real.log R) := by
  rcases Nat.eq_zero_or_pos R with (rfl | hR)
  · simp
    positivity
  have hstep : ∀ r ∈ Finset.Icc 1 R, (1 : ℝ) / (Nat.totient r : ℝ) =
      (1 / (r : ℝ)) * ((r : ℝ) / (Nat.totient r : ℝ)) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hφpos : 0 < Nat.totient r := Nat.totient_pos.mpr (by omega)
    have hφ : (Nat.totient r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  rw [Finset.sum_congr rfl hstep]
  have hexpand : ∀ r ∈ Finset.Icc 1 R,
      (1 / (r : ℝ)) * ((r : ℝ) / (Nat.totient r : ℝ)) =
        ∑ k ∈ r.divisors, (1 / (r : ℝ)) *
          ((((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 / (Nat.totient k : ℝ)) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    rw [real_div_totient_eq_sum_sq_moebius r (by omega), Finset.mul_sum]
  rw [Finset.sum_congr rfl hexpand,
    sum_icc_sum_divisors_swap₂ R (fun r k => (1 / (r : ℝ)) *
      ((((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 / (Nat.totient k : ℝ)))]
  have hfact : ∀ k ∈ Finset.Icc 1 R,
      ∑ m ∈ Finset.Icc 1 (R / k), (1 / ((k * m : ℕ) : ℝ)) *
          ((((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 / (Nat.totient k : ℝ)) =
        (((((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 / (Nat.totient k : ℝ)) / (k : ℝ)) *
          ∑ m ∈ Finset.Icc 1 (R / k), 1 / (m : ℝ) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp
  rw [Finset.sum_congr rfl hfact]
  have hlognn : 0 ≤ 1 + Real.log (R : ℝ) := by
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have := Real.log_nonneg hR1
    linarith
  have hharm : ∀ k ∈ Finset.Icc 1 R,
      (((((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 / (Nat.totient k : ℝ)) / (k : ℝ)) *
          ∑ m ∈ Finset.Icc 1 (R / k), 1 / (m : ℝ) ≤
        (((((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 / (Nat.totient k : ℝ)) / (k : ℝ)) *
          (1 + Real.log R) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hw : 0 ≤ ((((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 / (Nat.totient k : ℝ)) / (k : ℝ) := by
      positivity
    apply mul_le_mul_of_nonneg_left _ hw
    have hRk1 : 1 ≤ R / k := Nat.div_pos hk.2 hk.1
    calc ∑ m ∈ Finset.Icc 1 (R / k), 1 / (m : ℝ) ≤ 1 + Real.log ((R / k : ℕ) : ℝ) := sum_inv_le_one_add_log (R / k)
      _ ≤ 1 + Real.log R := by
          have hle : ((R / k : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast Nat.div_le_self R k
          have hpos : (0 : ℝ) < ((R / k : ℕ) : ℝ) := by exact_mod_cast hRk1
          have hlog := Real.log_le_log hpos hle
          linarith
  calc ∑ k ∈ Finset.Icc 1 R,
        (((((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 / (Nat.totient k : ℝ)) / (k : ℝ)) *
          ∑ m ∈ Finset.Icc 1 (R / k), 1 / (m : ℝ)
      ≤ ∑ k ∈ Finset.Icc 1 R,
          (((((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 / (Nat.totient k : ℝ)) / (k : ℝ)) *
            (1 + Real.log R) :=
        Finset.sum_le_sum hharm
    _ = (1 + Real.log R) * ∑ k ∈ Finset.Icc 1 R,
          ((((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 / (Nat.totient k : ℝ)) / (k : ℝ) := by
        rw [← Finset.sum_mul]; ring
    _ ≤ (1 + Real.log R) * Real.exp 1 := by
        apply mul_le_mul_of_nonneg_left _ hlognn
        have hdom := sum_sq_moebius_div_le_euler_prod R
        have halign : ∑ k ∈ Finset.Icc 1 R,
            ((((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 / (Nat.totient k : ℝ)) / (k : ℝ) =
            ∑ k ∈ Finset.Icc 1 R, (((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 /
              (k * (Nat.totient k : ℝ)) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.mem_Icc] at hk
          have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp
        rw [halign]
        calc ∑ k ∈ Finset.Icc 1 R, (((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 /
              (k * (Nat.totient k : ℝ))
            ≤ ∏ p ∈ (Finset.Icc 2 R).filter Nat.Prime, (1 + 1 / (p * (p - 1 : ℝ))) := hdom
          _ ≤ Real.exp (∑ p ∈ (Finset.Icc 2 R).filter Nat.Prime, 1 / (p * (p - 1 : ℝ))) := by
              apply prod_one_add_le_exp_sum
              intro p hp
              exact one_div_nat_mul_sub_one_nonneg p
          _ ≤ Real.exp 1 := by
              apply Real.exp_le_exp_of_le
              rcases Nat.lt_or_ge R 2 with hlt | hge
              · have : R = 1 := by omega
                rw [this]
                simp
              · exact sum_prime_inv_mul_sub_one_le_one R hge
    _ = Real.exp 1 * (1 + Real.log R) := by ring

/-- **Divisors are at most their base** — pointwise bound, so the count is
at most the base. Consumption site: the crude `τ(k) ≤ k` absorption in
row L6's outer sum. -/
theorem divisors_card_le_self (k : ℕ) (hk : k ≠ 0) : k.divisors.card ≤ k := by
  have hsub : k.divisors ⊆ Finset.Icc 1 k := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    rw [Finset.mem_Icc]
    exact ⟨Nat.pos_of_dvd_of_pos hd.1 (Nat.pos_of_ne_zero hk),
      Nat.le_of_dvd (Nat.pos_of_ne_zero hk) hd.1⟩
  calc k.divisors.card ≤ (Finset.Icc 1 k).card := Finset.card_le_card hsub
    _ = k := by rw [Nat.card_Icc]; omega

/-- **The τ-harmonic bound**: `Σ_{t≤Y} τ(t)/t ≤ (1+log Y)²` — the divisor
expansion of `τ`, the two-variable swap, and the harmonic comparison twice.
Consumption site: rows L4 and L6. -/
theorem sum_tau_div_le_one_add_log_sq (Y : ℕ) :
    ∑ t ∈ Finset.Icc 1 Y, ((Nat.divisors t).card : ℝ) / (t : ℝ) ≤ (1 + Real.log Y) ^ 2 := by
  rcases Nat.eq_zero_or_pos Y with (rfl | hY)
  · simp
  have hexpand : ∀ t ∈ Finset.Icc 1 Y, ((Nat.divisors t).card : ℝ) / (t : ℝ) =
      ∑ a ∈ t.divisors, (1 : ℝ) / t := by
    intro t ht
    rw [Finset.sum_const, nsmul_eq_mul]
    rw [Finset.mem_Icc] at ht
    have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  rw [Finset.sum_congr rfl hexpand]
  rw [sum_icc_sum_divisors_swap₂ Y (fun t a => (1 : ℝ) / t)]
  -- factor and bound
  have hfact : ∀ a ∈ Finset.Icc 1 Y,
      ∑ b ∈ Finset.Icc 1 (Y / a), (1 : ℝ) / (a * b : ℕ) =
        (1 / (a : ℝ)) * ∑ b ∈ Finset.Icc 1 (Y / a), 1 / (b : ℝ) := by
    intro a ha
    rw [Finset.mem_Icc] at ha
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    rw [Finset.mem_Icc] at hb
    have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp
  rw [Finset.sum_congr rfl hfact]
  have hlognn : 0 ≤ 1 + Real.log (Y : ℝ) := by
    have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
    have := Real.log_nonneg hY1
    linarith
  have hbound : ∀ a ∈ Finset.Icc 1 Y,
      (1 / (a : ℝ)) * ∑ b ∈ Finset.Icc 1 (Y / a), 1 / (b : ℝ) ≤
        (1 / (a : ℝ)) * (1 + Real.log Y) := by
    intro a ha
    rw [Finset.mem_Icc] at ha
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hYa1 : 1 ≤ Y / a := Nat.div_pos ha.2 ha.1
    calc ∑ b ∈ Finset.Icc 1 (Y / a), 1 / (b : ℝ) ≤ 1 + Real.log ((Y / a : ℕ) : ℝ) := sum_inv_le_one_add_log (Y / a)
      _ ≤ 1 + Real.log Y := by
          have hle : ((Y / a : ℕ) : ℝ) ≤ (Y : ℝ) := by exact_mod_cast Nat.div_le_self Y a
          have hpos : (0 : ℝ) < ((Y / a : ℕ) : ℝ) := by exact_mod_cast hYa1
          have hlog := Real.log_le_log hpos hle
          linarith
  calc ∑ a ∈ Finset.Icc 1 Y, (1 / (a : ℝ)) * ∑ b ∈ Finset.Icc 1 (Y / a), 1 / (b : ℝ)
      ≤ ∑ a ∈ Finset.Icc 1 Y, (1 / (a : ℝ)) * (1 + Real.log Y) := Finset.sum_le_sum hbound
    _ = (1 + Real.log Y) * ∑ a ∈ Finset.Icc 1 Y, 1 / (a : ℝ) := by
        rw [← Finset.sum_mul]; ring
    _ ≤ (1 + Real.log Y) * (1 + Real.log Y) := by
        apply mul_le_mul_of_nonneg_left _ hlognn
        exact sum_inv_le_one_add_log Y
    _ = (1 + Real.log Y) ^ 2 := by ring

/-- **Row L4 of the consumption table**: `Σ_{m≤N} τ(m)² ≤ N(1+log N)⁴`.
The proof expands one copy of `τ` as a divisor sum, swaps, applies
τ-submultiplicativity (row L7), and applies the τ-harmonic bound twice.
No fourfold-divisor-function machinery is needed on this route.
Consumption site: the τ-weights after Cauchy–Schwarz separation in the
chain sums of the assembly. -/
theorem sum_tau_sq_le (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, ((Nat.divisors m).card : ℝ) ^ 2 ≤
      (N : ℝ) * (1 + Real.log N) ^ 4 := by
  rcases Nat.eq_zero_or_pos N with (rfl | hN)
  · simp
  have hlognn : 0 ≤ 1 + Real.log (N : ℝ) := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have := Real.log_nonneg hN1
    linarith
  -- step 1: pull out the factor N crudely
  have hstep1 : ∑ m ∈ Finset.Icc 1 N, ((Nat.divisors m).card : ℝ) ^ 2 ≤
      ∑ m ∈ Finset.Icc 1 N, (N : ℝ) * (((Nat.divisors m).card : ℝ) ^ 2 / m) := by
    apply Finset.sum_le_sum
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hle : (m : ℝ) ≤ N := by exact_mod_cast hm.2
    have hnn : 0 ≤ ((Nat.divisors m).card : ℝ) ^ 2 / m := by positivity
    calc ((Nat.divisors m).card : ℝ) ^ 2
        = (((Nat.divisors m).card : ℝ) ^ 2 / m) * m := by field_simp
      _ ≤ (((Nat.divisors m).card : ℝ) ^ 2 / m) * N := by
          exact mul_le_mul_of_nonneg_left hle hnn
      _ = (N : ℝ) * (((Nat.divisors m).card : ℝ) ^ 2 / m) := by ring
  calc ∑ m ∈ Finset.Icc 1 N, ((Nat.divisors m).card : ℝ) ^ 2
      ≤ ∑ m ∈ Finset.Icc 1 N, (N : ℝ) * (((Nat.divisors m).card : ℝ) ^ 2 / m) := hstep1
    _ = (N : ℝ) * ∑ m ∈ Finset.Icc 1 N, ((Nat.divisors m).card : ℝ) ^ 2 / m := by
        rw [Finset.mul_sum]
    _ ≤ (N : ℝ) * (1 + Real.log N) ^ 4 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        -- expand one copy of tau and swap
        have hexpand : ∀ m ∈ Finset.Icc 1 N, ((Nat.divisors m).card : ℝ) ^ 2 / m =
            ∑ a ∈ m.divisors, ((Nat.divisors m).card : ℝ) / m := by
          intro m hm
          rw [Finset.mem_Icc] at hm
          have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [Finset.sum_const, nsmul_eq_mul]
          field_simp
        rw [Finset.sum_congr rfl hexpand]
        rw [sum_icc_sum_divisors_swap₂ N (fun m a => ((Nat.divisors m).card : ℝ) / m)]
        -- submultiplicativity pointwise
        have hpoint : ∀ a ∈ Finset.Icc 1 N, ∀ b ∈ Finset.Icc 1 (N / a),
            ((Nat.divisors (a * b)).card : ℝ) / ((a * b : ℕ) : ℝ) ≤
              ((Nat.divisors a).card : ℝ) / a * (((Nat.divisors b).card : ℝ) / b) := by
          intro a ha b hb
          rw [Finset.mem_Icc] at ha hb
          have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hsub : (Nat.divisors (a * b)).card ≤ (Nat.divisors a).card * (Nat.divisors b).card :=
            tau_mul_le a b
          have hsubR : ((Nat.divisors (a * b)).card : ℝ) ≤
              ((Nat.divisors a).card : ℝ) * (Nat.divisors b).card := by exact_mod_cast hsub
          push_cast at hsubR ⊢
          rw [_root_.div_mul_div_comm]
          gcongr
        -- factor per-a and apply the tau-harmonic bound twice
        have hfact : ∀ a ∈ Finset.Icc 1 N,
            ∑ b ∈ Finset.Icc 1 (N / a), ((Nat.divisors (a * b)).card : ℝ) / ((a * b : ℕ) : ℝ) ≤
              ((Nat.divisors a).card : ℝ) / a * (1 + Real.log N) ^ 2 := by
          intro a ha
          rw [Finset.mem_Icc] at ha
          calc ∑ b ∈ Finset.Icc 1 (N / a), ((Nat.divisors (a * b)).card : ℝ) / ((a * b : ℕ) : ℝ)
              ≤ ∑ b ∈ Finset.Icc 1 (N / a),
                  ((Nat.divisors a).card : ℝ) / a * (((Nat.divisors b).card : ℝ) / b) :=
                Finset.sum_le_sum (fun b hb => hpoint a (Finset.mem_Icc.mpr ha) b hb)
            _ = ((Nat.divisors a).card : ℝ) / a *
                  ∑ b ∈ Finset.Icc 1 (N / a), ((Nat.divisors b).card : ℝ) / b := by
                rw [Finset.mul_sum]
            _ ≤ ((Nat.divisors a).card : ℝ) / a * (1 + Real.log N) ^ 2 := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                have hNa1 : 1 ≤ N / a := Nat.div_pos ha.2 ha.1
                have hb := sum_tau_div_le_one_add_log_sq (N / a)
                have hle : ((N / a : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_le_self N a
                have hpos : (0 : ℝ) < ((N / a : ℕ) : ℝ) := by exact_mod_cast hNa1
                have hlog := Real.log_le_log hpos hle
                have hsq : (1 + Real.log ((N / a : ℕ) : ℝ)) ^ 2 ≤ (1 + Real.log N) ^ 2 := by
                  have hs0 : 0 ≤ 1 + Real.log ((N / a : ℕ) : ℝ) := by
                    have hN1 : (1 : ℝ) ≤ ((N / a : ℕ) : ℝ) := by exact_mod_cast hNa1
                    have := Real.log_nonneg hN1
                    linarith
                  have hs1 : 1 + Real.log ((N / a : ℕ) : ℝ) ≤ 1 + Real.log N := by linarith [hlog]
                  nlinarith [mul_le_mul hs1 hs1 hs0 hlognn]
                calc ∑ b ∈ Finset.Icc 1 (N / a), ((Nat.divisors b).card : ℝ) / b
                    ≤ (1 + Real.log ((N / a : ℕ) : ℝ)) ^ 2 := hb
                  _ ≤ (1 + Real.log N) ^ 2 := hsq
        calc ∑ a ∈ Finset.Icc 1 N,
              ∑ b ∈ Finset.Icc 1 (N / a), ((Nat.divisors (a * b)).card : ℝ) / ((a * b : ℕ) : ℝ)
            ≤ ∑ a ∈ Finset.Icc 1 N, ((Nat.divisors a).card : ℝ) / a * (1 + Real.log N) ^ 2 :=
              Finset.sum_le_sum hfact
          _ = (1 + Real.log N) ^ 2 *
                ∑ a ∈ Finset.Icc 1 N, ((Nat.divisors a).card : ℝ) / a := by
              rw [← Finset.sum_mul]; ring
          _ ≤ (1 + Real.log N) ^ 2 * (1 + Real.log N) ^ 2 := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact sum_tau_div_le_one_add_log_sq N
          _ = (1 + Real.log N) ^ 4 := by ring

/-- **Row L5 of the consumption table — the exact dyadic partial sum**:
`Σ_{j≤J} (j+2)²/2^j = 22 − (J²+8J+18)/2^J`, by induction and algebra. -/
theorem dyadic_series_exact (J : ℕ) :
    ∑ j ∈ Finset.range (J + 1), ((j + 2 : ℕ) ^ 2 : ℝ) / (2 ^ j : ℝ) =
      22 - ((J : ℝ) ^ 2 + 8 * J + 18) / (2 ^ J : ℝ) := by
  induction J with
  | zero =>
    simp
    norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

/-- **Row L5 of the consumption table**: the dyadic absorption constants
are bounded by `26` — indeed by `22`, since the exact residual is positive. -/
theorem dyadic_series_le_26 (J : ℕ) :
    ∑ j ∈ Finset.range (J + 1), ((j + 2 : ℕ) ^ 2 : ℝ) / (2 ^ j : ℝ) ≤ 26 := by
  rw [dyadic_series_exact J]
  have hpos : 0 ≤ ((J : ℝ) ^ 2 + 8 * J + 18) / (2 ^ J : ℝ) := by positivity
  linarith

/-- **Row L6 of the consumption table**: `Σ_{m≤X} τ(m)/φ(m) ≤ e·(1+log X)³`
— by the direct multiplicative route the audit sanctions: the divisor
expansion of `m/φ(m)`, the two-variable swap, τ-submultiplicativity, the
τ-harmonic bound, the crude `τ(k) ≤ k` absorption, and row L2. -/
theorem sum_tau_div_totient_le (X : ℕ) :
    ∑ m ∈ Finset.Icc 1 X, ((Nat.divisors m).card : ℝ) / (Nat.totient m : ℝ) ≤
      Real.exp 1 * (1 + Real.log X) ^ 3 := by
  rcases Nat.eq_zero_or_pos X with (rfl | hX)
  · simp
    positivity
  have hlognn : 0 ≤ 1 + Real.log (X : ℝ) := by
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have := Real.log_nonneg hX1
    linarith
  -- step 1: tau/phi = (tau/m)(m/phi), expand m/phi, swap
  have hstep : ∀ m ∈ Finset.Icc 1 X,
      ((Nat.divisors m).card : ℝ) / (Nat.totient m : ℝ) =
        (((Nat.divisors m).card : ℝ) / m) * ((m : ℝ) / (Nat.totient m : ℝ)) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hφ : (Nat.totient m : ℝ) ≠ 0 := by
      have := Nat.totient_pos.mpr (show 0 < m by omega)
      positivity
    field_simp
  rw [Finset.sum_congr rfl hstep]
  have hexpand : ∀ m ∈ Finset.Icc 1 X,
      (((Nat.divisors m).card : ℝ) / m) * ((m : ℝ) / (Nat.totient m : ℝ)) =
        ∑ k ∈ m.divisors, (((Nat.divisors m).card : ℝ) / m) *
          ((((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 / (Nat.totient k : ℝ)) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    rw [real_div_totient_eq_sum_sq_moebius m (by omega), Finset.mul_sum]
  rw [Finset.sum_congr rfl hexpand,
    sum_icc_sum_divisors_swap₂ X (fun m k => (((Nat.divisors m).card : ℝ) / m) *
      ((((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 / (Nat.totient k : ℝ)))]
  -- step 2: pointwise submultiplicativity and factoring
  have hpoint : ∀ k ∈ Finset.Icc 1 X, ∀ t ∈ Finset.Icc 1 (X / k),
      (((Nat.divisors (k * t)).card : ℝ) / ((k * t : ℕ) : ℝ)) *
          ((((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 / (Nat.totient k : ℝ)) ≤
        (((((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 * ((Nat.divisors k).card : ℝ) /
            ((k : ℝ) * (Nat.totient k : ℝ)))) *
          (((Nat.divisors t).card : ℝ) / t) := by
    intro k hk t ht
    rw [Finset.mem_Icc] at hk ht
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub : (Nat.divisors (k * t)).card ≤ (Nat.divisors k).card * (Nat.divisors t).card :=
      tau_mul_le k t
    have hsubR : ((Nat.divisors (k * t)).card : ℝ) ≤
        ((Nat.divisors k).card : ℝ) * (Nat.divisors t).card := by exact_mod_cast hsub
    push_cast at hsubR ⊢
    have hw : 0 ≤ (((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 / (Nat.totient k : ℝ) := by positivity
    have hdiv : ((Nat.divisors (k * t)).card : ℝ) / ((k : ℝ) * t) ≤
        (((Nat.divisors k).card : ℝ) * (Nat.divisors t).card) / ((k : ℝ) * t) := by
      apply div_le_div_of_nonneg_right hsubR (by positivity)
    calc (((Nat.divisors (k * t)).card : ℝ) / ((k : ℝ) * t)) *
            ((((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 / (Nat.totient k : ℝ))
        ≤ ((((Nat.divisors k).card : ℝ) * (Nat.divisors t).card) / ((k : ℝ) * t)) *
            ((((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 / (Nat.totient k : ℝ)) := by
          apply mul_le_mul_of_nonneg_right hdiv hw
      _ = (((((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 * ((Nat.divisors k).card : ℝ) /
              ((k : ℝ) * (Nat.totient k : ℝ)))) *
            (((Nat.divisors t).card : ℝ) / t) := by
          field_simp
  -- step 3: factor the t-sum and bound
  have hfact : ∀ k ∈ Finset.Icc 1 X,
      ∑ t ∈ Finset.Icc 1 (X / k), (((Nat.divisors (k * t)).card : ℝ) / ((k * t : ℕ) : ℝ)) *
          ((((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 / (Nat.totient k : ℝ)) ≤
        (((((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 * ((Nat.divisors k).card : ℝ) /
            ((k : ℝ) * (Nat.totient k : ℝ)))) * (1 + Real.log X) ^ 2 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    calc ∑ t ∈ Finset.Icc 1 (X / k), (((Nat.divisors (k * t)).card : ℝ) / ((k * t : ℕ) : ℝ)) *
            ((((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 / (Nat.totient k : ℝ))
        ≤ ∑ t ∈ Finset.Icc 1 (X / k),
            (((((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 * ((Nat.divisors k).card : ℝ) /
                ((k : ℝ) * (Nat.totient k : ℝ)))) *
              (((Nat.divisors t).card : ℝ) / t) :=
          Finset.sum_le_sum (fun t ht => hpoint k (Finset.mem_Icc.mpr hk) t ht)
      _ = (((((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 * ((Nat.divisors k).card : ℝ) /
              ((k : ℝ) * (Nat.totient k : ℝ)))) *
            ∑ t ∈ Finset.Icc 1 (X / k), ((Nat.divisors t).card : ℝ) / t := by
          rw [Finset.mul_sum]
      _ ≤ (((((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 * ((Nat.divisors k).card : ℝ) /
              ((k : ℝ) * (Nat.totient k : ℝ)))) * (1 + Real.log X) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hXk1 : 1 ≤ X / k := Nat.div_pos hk.2 hk.1
          have hb := sum_tau_div_le_one_add_log_sq (X / k)
          have hle : ((X / k : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.div_le_self X k
          have hpos : (0 : ℝ) < ((X / k : ℕ) : ℝ) := by exact_mod_cast hXk1
          have hlog := Real.log_le_log hpos hle
          have hsq : (1 + Real.log ((X / k : ℕ) : ℝ)) ^ 2 ≤ (1 + Real.log X) ^ 2 := by
            have hs0 : 0 ≤ 1 + Real.log ((X / k : ℕ) : ℝ) := by
              have hX1 : (1 : ℝ) ≤ ((X / k : ℕ) : ℝ) := by exact_mod_cast hXk1
              have := Real.log_nonneg hX1
              linarith
            have hs1 : 1 + Real.log ((X / k : ℕ) : ℝ) ≤ 1 + Real.log X := by linarith [hlog]
            nlinarith [mul_le_mul hs1 hs1 hs0 hlognn]
          calc ∑ t ∈ Finset.Icc 1 (X / k), ((Nat.divisors t).card : ℝ) / t
              ≤ (1 + Real.log ((X / k : ℕ) : ℝ)) ^ 2 := hb
            _ ≤ (1 + Real.log X) ^ 2 := hsq
  -- step 4: outer sum, crude absorption, row L2
  calc ∑ k ∈ Finset.Icc 1 X, ∑ t ∈ Finset.Icc 1 (X / k),
        (((Nat.divisors (k * t)).card : ℝ) / ((k * t : ℕ) : ℝ)) *
          ((((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 / (Nat.totient k : ℝ))
      ≤ ∑ k ∈ Finset.Icc 1 X,
          (((((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 * ((Nat.divisors k).card : ℝ) /
              ((k : ℝ) * (Nat.totient k : ℝ)))) * (1 + Real.log X) ^ 2 :=
        Finset.sum_le_sum hfact
    _ = (1 + Real.log X) ^ 2 * ∑ k ∈ Finset.Icc 1 X,
          ((((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 * ((Nat.divisors k).card : ℝ) /
              ((k : ℝ) * (Nat.totient k : ℝ))) := by
        rw [← Finset.sum_mul]; ring
    _ ≤ (1 + Real.log X) ^ 2 * (Real.exp 1 * (1 + Real.log X)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hcrude : ∀ k ∈ Finset.Icc 1 X,
            (((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 * ((Nat.divisors k).card : ℝ) /
                ((k : ℝ) * (Nat.totient k : ℝ)) ≤
              (1 : ℝ) / (Nat.totient k : ℝ) := by
          intro k hk
          rw [Finset.mem_Icc] at hk
          have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hφ : (0 : ℝ) < (Nat.totient k : ℝ) := by
            have h1 : 0 < Nat.totient k := Nat.totient_pos.mpr (show 0 < k by omega)
            exact_mod_cast h1
          have hμ : (((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 ≤ 1 := by
            have hmsq : (((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 =
                if Squarefree k then (1 : ℝ) else 0 := by
              have h2 : (((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 =
                  (((ArithmeticFunction.moebius k) ^ 2 : ℤ) : ℝ) := by
                push_cast
                ring
              rw [h2, ArithmeticFunction.moebius_sq]
              split_ifs <;> simp
            rw [hmsq]
            split_ifs <;> norm_num
          have hτ : ((Nat.divisors k).card : ℝ) ≤ k := by
            exact_mod_cast divisors_card_le_self k (by omega)
          calc (((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 * ((Nat.divisors k).card : ℝ) /
                ((k : ℝ) * (Nat.totient k : ℝ))
              ≤ (1 : ℝ) * k / ((k : ℝ) * (Nat.totient k : ℝ)) := by
                apply div_le_div_of_nonneg_right _ (by positivity)
                calc (((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 * ((Nat.divisors k).card : ℝ)
                    ≤ 1 * k := by
                      apply mul_le_mul hμ hτ (by positivity) (by norm_num)
                  _ = (1 : ℝ) * k := by ring
            _ = (1 : ℝ) / (Nat.totient k : ℝ) := by
                field_simp
        calc ∑ k ∈ Finset.Icc 1 X,
              ((((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 * ((Nat.divisors k).card : ℝ) /
                  ((k : ℝ) * (Nat.totient k : ℝ)))
            ≤ ∑ k ∈ Finset.Icc 1 X, (1 : ℝ) / (Nat.totient k : ℝ) :=
              Finset.sum_le_sum hcrude
          _ ≤ Real.exp 1 * (1 + Real.log X) := sum_inv_totient_le_exp_mul_one_add_log X
    _ = Real.exp 1 * (1 + Real.log X) ^ 3 := by ring
