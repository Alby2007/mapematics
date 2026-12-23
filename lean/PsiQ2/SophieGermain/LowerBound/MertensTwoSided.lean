import PsiQ2.SophieGermain.LowerBound.BrunMertensRefined
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Mertens' estimates, two-sided, with explicit constants (Brief 72, WS2)

Elementary and unconditional. Everything here is about the primes on average, by
Chebyshev-type arguments; nothing is asserted about primes in progressions.

* `sum_primesLE_log_div_ge`: `Σ_{p ⩽ n} (log p)/p ⩾ log n − 3` for `n ⩾ 1`. With
  Brief 44's `sum_primesLE_log_div_le_log_add_log4` this is
  `Σ_{p ⩽ n} (log p)/p = log n + O(1)`, both sides explicit. The route:
  `log n! = Σ_{d ⩽ n} Λ(d)⌊n/d⌋ ⩽ n Σ_{d ⩽ n} Λ(d)/d`, the bound
  `n^n/n! ⩽ e^n`, and the prime powers removed through
  `Σ_{m ⩾ 2} log m/(m(m − 1)) ⩽ 2` (an exact telescope).
* `sum_prime_reciprocal_Ioc_le`: Mertens' second theorem on an interval with error,
  `Σ_{Y < p ⩽ N} 1/p ⩽ log log N − log log Y + 6/log Y` for `2 ⩽ Y ⩽ N`, by exact
  discrete Abel summation.
* `prod_inv_one_sub_le`: the dimension condition (GSM 203 Axiom 2, `κ = 1`, p. 187)
  for the density `1/(p − 1)` on odd primes, in the book's exact form
  `Π_{y₁ < p ⩽ y₂} (1 − 1/(p − 1))^{−1} ⩽ (1 + C₀/log y₁)(log y₂/log y₁)` for
  `3/2 ⩽ y₁ ⩽ y₂`, with `C₀ = 22 e^{32}`.
* `prod_one_sub_ge`: `Π_{2 < p ⩽ N} (1 − 1/(p − 1)) ⩾ c₀/log N`.

The matching lower bound in Mertens' second theorem is not needed by the
fundamental lemma (which uses only the upper bounds (19.13)–(19.14)) and is not
proved.
-/

noncomputable section

open Finset ArithmeticFunction

namespace PsiQ2

namespace MertensTwoSided

/-! ### The telescope for `log m/(m(m − 1))` -/

/-- `log a/(a(a − 1)) ⩽ (log(a − 1) + 2)/(a − 1) − (log a + 2)/a` for real `a ⩾ 2`:
the numerator of the right side times `a(a − 1)` is `log a − a log(a/(a − 1)) + 2`,
and `a log(a/(a − 1)) ⩽ a/(a − 1) ⩽ 2`. -/
theorem log_div_mul_pred_le_diff (a : ℝ) (ha : 2 ≤ a) :
    Real.log a / (a * (a - 1)) ≤
      (Real.log (a - 1) + 2) / (a - 1) - (Real.log a + 2) / a := by
  have ha1 : (0 : ℝ) < a - 1 := by linarith
  have ha0 : (0 : ℝ) < a := by linarith
  -- log(a/(a−1)) ⩽ 1/(a − 1)
  have hq : Real.log (a / (a - 1)) ≤ 1 / (a - 1) := by
    have := Real.log_le_sub_one_of_pos (show 0 < a / (a - 1) by positivity)
    have he : a / (a - 1) - 1 = 1 / (a - 1) := by field_simp; ring
    linarith
  have hsplit : Real.log (a / (a - 1)) = Real.log a - Real.log (a - 1) :=
    Real.log_div ha0.ne' ha1.ne'
  have key : Real.log a ≤
      a * (Real.log (a - 1) + 2) - (a - 1) * (Real.log a + 2) := by
    have h1 : a * (Real.log a - Real.log (a - 1)) ≤ a * (1 / (a - 1)) := by
      rw [← hsplit]; exact mul_le_mul_of_nonneg_left hq ha0.le
    have h2 : a * (1 / (a - 1)) ≤ 2 := by
      rw [mul_one_div, div_le_iff₀ ha1]; linarith
    nlinarith
  rw [div_sub_div _ _ ha1.ne' ha0.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  have hpos : 0 < a * (a - 1) := by positivity
  have : Real.log a * ((a - 1) * a) ≤
      ((Real.log (a - 1) + 2) * a - (a - 1) * (Real.log a + 2)) * (a * (a - 1)) := by
    have e1 : Real.log a * ((a - 1) * a) = Real.log a * (a * (a - 1)) := by ring
    have e2 : (Real.log (a - 1) + 2) * a - (a - 1) * (Real.log a + 2) =
        a * (Real.log (a - 1) + 2) - (a - 1) * (Real.log a + 2) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right key hpos.le
  linarith

/-- `Σ_{2 ⩽ m ⩽ n} log m/(m(m − 1)) ⩽ 2`, by the telescope of
`log_div_mul_pred_le_diff`. -/
theorem sum_log_div_mul_pred_le_two (n : ℕ) :
    ∑ m ∈ Icc 2 n, Real.log m / ((m : ℝ) * ((m : ℝ) - 1)) ≤ 2 := by
  rcases lt_or_ge n 2 with hn | hn
  · rw [Finset.Icc_eq_empty (by omega)]; simp
  set F : ℕ → ℝ := fun k => -((Real.log k + 2) / k) with hF
  have hterm : ∀ m ∈ Icc 2 n, Real.log m / ((m : ℝ) * ((m : ℝ) - 1)) ≤ F m - F (m - 1) := by
    intro m hm
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    have hc : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have := log_div_mul_pred_le_diff (m : ℝ) (by exact_mod_cast hm2)
    simp only [hF, hc]
    linarith
  have htel := sum_Icc_backward_diff 2 F hn
  have hF1 : F (2 - 1) = -2 := by simp [hF]
  have hFn : F n ≤ 0 := by
    simp only [hF, neg_nonpos]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    positivity
  calc ∑ m ∈ Icc 2 n, Real.log m / ((m : ℝ) * ((m : ℝ) - 1))
      ≤ ∑ m ∈ Icc 2 n, (F m - F (m - 1)) := Finset.sum_le_sum hterm
    _ = F n - F (2 - 1) := htel
    _ ≤ 2 := by rw [hF1]; linarith

/-! ### The prime powers -/

/-- The prime-power part of `Σ_{d ⩽ n} Λ(d)/d` is at most `2`: grouping the
non-prime prime powers `d = p^k` (`k ⩾ 2`) by `p = minFac d`, each group is at most
`log p · Σ_{k ⩾ 2} p^{−k} ⩽ log p/(p(p − 1))`, and these sum to at most `2`. -/
theorem sum_vonMangoldt_div_sub_primes_le (n : ℕ) :
    ∑ d ∈ Icc 1 n, Λ d / d - ∑ p ∈ n.primesLE, Real.log p / p ≤ 2 := by
  classical
  -- split the Λ-sum into primes and non-primes
  have hsplit : ∑ d ∈ Icc 1 n, Λ d / d =
      ∑ d ∈ (Icc 1 n).filter Nat.Prime, Λ d / d +
        ∑ d ∈ (Icc 1 n).filter (fun d => ¬ d.Prime), Λ d / d :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hprimes : ∑ d ∈ (Icc 1 n).filter Nat.Prime, Λ d / d =
      ∑ p ∈ n.primesLE, Real.log p / p := by
    have hset : (Icc 1 n).filter Nat.Prime = n.primesLE := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.primesLE_eq_filter_range, Finset.mem_range]
      constructor
      · rintro ⟨⟨_, h2⟩, hp⟩; exact ⟨by omega, hp⟩
      · rintro ⟨h1, hp⟩; exact ⟨⟨hp.one_lt.le, by omega⟩, hp⟩
    rw [hset]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    rw [vonMangoldt_apply_prime hpp]
  -- the non-prime part is supported on the prime powers `p^k`, `k ⩾ 2`
  set T := (Icc 1 n).filter (fun d => ¬ d.Prime) with hT
  set U := (n.primesLE ×ˢ Icc 2 n) with hU
  set f : ℕ → ℝ := fun d => Λ d / d with hf
  have hf0 : ∀ d, 0 ≤ f d := fun d => div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)
  have hsub : ∑ d ∈ T, f d ≤ ∑ d ∈ U.image (fun pk => pk.1 ^ pk.2), f d := by
    rw [← Finset.sum_filter_ne_zero]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ => hf0 d)
    intro d hd
    simp only [Finset.mem_filter, hT, Finset.mem_Icc] at hd
    obtain ⟨⟨⟨hd1, hdn⟩, hnp⟩, hne⟩ := hd
    have hΛ : Λ d ≠ 0 := by
      intro h; apply hne; simp [hf, h]
    have hpp : IsPrimePow d := by
      by_contra h; exact hΛ (vonMangoldt_eq_zero_iff.mpr h)
    obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    have hk2 : 2 ≤ k := by
      rcases Nat.lt_or_ge k 2 with h | h
      · exfalso; apply hnp
        have : k = 1 := by omega
        rw [this, pow_one]; exact hq
      · exact h
    simp only [Finset.mem_image, hU, Finset.mem_product, Finset.mem_Icc, Prod.exists]
    refine ⟨q, k, ⟨?_, hk2, ?_⟩, rfl⟩
    · simp only [Nat.primesLE_eq_filter_range, Finset.mem_filter, Finset.mem_range]
      exact ⟨by
        have : q ≤ q ^ k := Nat.le_self_pow (by omega) q
        omega, hq⟩
    · have : k < q ^ k := Nat.lt_pow_self hq.one_lt
      omega
  have hinj : Set.InjOn (fun pk : ℕ × ℕ => pk.1 ^ pk.2) U := by
    intro a ha b hb hab
    simp only [hU, Finset.coe_product, Set.mem_prod, Finset.mem_coe,
      Nat.primesLE_eq_filter_range, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at ha hb
    simp only at hab
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    simp only at ha hb hab
    have ha2 : a2 = (a2 - 1) + 1 := by omega
    have hb2 : b2 = (b2 - 1) + 1 := by omega
    rw [ha2, hb2] at hab
    obtain ⟨h1, h2⟩ := Nat.Prime.pow_inj ha.1.2 hb.1.2 hab
    simp only [Prod.mk.injEq]
    exact ⟨h1, by omega⟩
  have himg : ∑ d ∈ U.image (fun pk => pk.1 ^ pk.2), f d =
      ∑ p ∈ n.primesLE, ∑ k ∈ Icc 2 n, Real.log p / (p : ℝ) ^ k := by
    rw [Finset.sum_image hinj, hU, Finset.sum_product]
    refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun k hk => ?_
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
    simp only [hf]
    rw [vonMangoldt_apply_pow hk0, vonMangoldt_apply_prime hpp]
    push_cast; ring
  -- each geometric tail is at most `log p/(p(p − 1))`
  have hgeom : ∀ p ∈ n.primesLE,
      ∑ k ∈ Icc 2 n, Real.log p / (p : ℝ) ^ k ≤ Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) := by
    intro p hp
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hr0 : (0 : ℝ) ≤ 1 / p := by positivity
    have hr1 : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
    have hrw : ∑ k ∈ Icc 2 n, Real.log p / (p : ℝ) ^ k =
        Real.log p * ∑ k ∈ Ico 2 (n + 1), (1 / (p : ℝ)) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr (by ext k; simp) fun k _ => ?_
      rw [one_div_pow, mul_one_div]
    rw [hrw]
    have hg := geom_sum_Ico_le_of_lt_one (m := 2) (n := n + 1) hr0 hr1
    have hval : (1 / (p : ℝ)) ^ 2 / (1 - 1 / p) = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    calc Real.log p * ∑ k ∈ Ico 2 (n + 1), (1 / (p : ℝ)) ^ k
        ≤ Real.log p * ((1 / (p : ℝ)) ^ 2 / (1 - 1 / p)) :=
          mul_le_mul_of_nonneg_left hg hlog
      _ = Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) := by rw [hval, mul_one_div]
  -- the primes inside `[2, n]`
  have hprim : ∑ p ∈ n.primesLE, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      ∑ m ∈ Icc 2 n, Real.log m / ((m : ℝ) * ((m : ℝ) - 1)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro p hp
      simp only [Nat.primesLE_eq_filter_range, Finset.mem_filter, Finset.mem_range] at hp
      simp only [Finset.mem_Icc]
      exact ⟨hp.2.two_le, by omega⟩
    · intro m hm _
      have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      have : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
      have : 0 < (m : ℝ) * ((m : ℝ) - 1) := by nlinarith
      positivity
  have hT2 : ∑ d ∈ T, f d ≤ 2 := by
    calc ∑ d ∈ T, f d ≤ _ := hsub
      _ = _ := himg
      _ ≤ _ := Finset.sum_le_sum hgeom
      _ ≤ _ := hprim
      _ ≤ 2 := sum_log_div_mul_pred_le_two n
  have : ∑ d ∈ Icc 1 n, Λ d / d = ∑ p ∈ n.primesLE, Real.log p / p + ∑ d ∈ T, f d := by
    rw [hsplit, hprimes]
  linarith

/-! ### Mertens' first theorem, from below -/

/-- `n log n − n ⩽ Σ_{k ⩽ n} log k`, from `n^n/n! ⩽ e^n`. -/
theorem sum_log_ge (n : ℕ) :
    (n : ℝ) * Real.log n - n ≤ ∑ k ∈ Icc 1 n, Real.log k := by
  have hprod : ∑ k ∈ Icc 1 n, Real.log k = Real.log (n.factorial : ℝ) := by
    have hI : Icc 1 n = Ico 1 (n + 1) := by ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hI, ← Finset.prod_Ico_id_eq_factorial, Nat.cast_prod, Real.log_prod]
    intro k hk
    have := (Finset.mem_Ico.mp hk).1
    exact_mod_cast (by omega : k ≠ 0)
  rw [hprod]
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpow : (0 : ℝ) < (n : ℝ) ^ n := by positivity
  have hlog := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div hpow.ne' hf.ne', Real.log_pow] at hlog
  linarith

/-- `Σ_{d ⩽ n} Λ(d)/d ⩾ log n − 1` for `n ⩾ 1`: `log n! = Σ Λ(d)⌊n/d⌋ ⩽ n Σ Λ(d)/d`. -/
theorem sum_vonMangoldt_div_ge (n : ℕ) (hn : 1 ≤ n) :
    Real.log n - 1 ≤ ∑ d ∈ Icc 1 n, Λ d / d := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hswap := sum_log_eq_sum_vonMangoldt_mul_div n
  have hle : ∑ d ∈ Icc 1 n, Λ d * ((n / d : ℕ) : ℝ) ≤ (n : ℝ) * ∑ d ∈ Icc 1 n, Λ d / d := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (Finset.mem_Icc.mp hd).1
    have : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d := Nat.cast_div_le
    calc Λ d * ((n / d : ℕ) : ℝ) ≤ Λ d * ((n : ℝ) / d) :=
          mul_le_mul_of_nonneg_left this vonMangoldt_nonneg
      _ = (n : ℝ) * (Λ d / d) := by ring
  have h1 := sum_log_ge n
  have : (n : ℝ) * (Real.log n - 1) ≤ (n : ℝ) * ∑ d ∈ Icc 1 n, Λ d / d := by
    nlinarith
  exact le_of_mul_le_mul_left this hn'

/-- **Mertens' first theorem, lower half.** `Σ_{p ⩽ n} (log p)/p ⩾ log n − 3` for
`n ⩾ 1`. With `sum_primesLE_log_div_le_log_add_log4` (Brief 44):
`log n − 3 ⩽ Σ_{p ⩽ n} (log p)/p ⩽ log n + log 4`. Unconditional and elementary. -/
theorem sum_primesLE_log_div_ge (n : ℕ) (hn : 1 ≤ n) :
    Real.log n - 3 ≤ ∑ p ∈ n.primesLE, Real.log p / p := by
  have h1 := sum_vonMangoldt_div_ge n hn
  have h2 := sum_vonMangoldt_div_sub_primes_le n
  linarith

/-! ### Discrete Abel summation and Mertens' second theorem on an interval -/

/-- Exact discrete Abel summation over `(x, x + k]`, real form. -/
theorem abel_real (B w : ℕ → ℝ) (x : ℕ) : ∀ k : ℕ,
    ∑ i ∈ Ioc x (x + k), (B i - B (i - 1)) * w i =
      ∑ i ∈ Ioc x (x + k), B i * (w i - w (i + 1)) - B x * w (x + 1) +
        B (x + k) * w (x + k + 1)
  | 0 => by simp
  | k + 1 => by
    have ih := abel_real B w x k
    rw [show x + (k + 1) = x + k + 1 by ring, sum_Ioc_succ_top (by omega),
      sum_Ioc_succ_top (by omega), ih, show x + k + 1 - 1 = x + k by omega]
    ring

/-- The partial sums `B(i) = Σ_{p ⩽ i} (log p)/p`. -/
def primeLogSum (i : ℕ) : ℝ := ∑ p ∈ i.primesLE, Real.log p / p

/-- The increment of `primeLogSum` at `i ⩾ 1` is `log i/i` at primes and `0`
otherwise. -/
theorem primeLogSum_sub (i : ℕ) (hi : 1 ≤ i) :
    primeLogSum i - primeLogSum (i - 1) = if i.Prime then Real.log i / i else 0 := by
  unfold primeLogSum
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [show j + 1 - 1 = j by omega, Nat.primesLE_eq_filter_range,
    Nat.primesLE_eq_filter_range, Finset.range_add_one, Finset.filter_insert]
  split_ifs with hp
  · rw [Finset.sum_insert (by simp)]; ring
  · ring

/-- The Abel weight `1/log i`. -/
def invLogN (i : ℕ) : ℝ := (Real.log i)⁻¹

theorem invLogN_succ (i : ℕ) : invLogN (i + 1) = (Real.log ((i : ℝ) + 1))⁻¹ := by
  simp [invLogN]

/-- **Mertens' second theorem on an interval, with error.** For `2 ⩽ Y ⩽ N`,
`Σ_{Y < p ⩽ N} 1/p ⩽ log log N − log log Y + 6/log Y`. Unconditional: exact Abel
summation against `w(i) = 1/log i`, the two-sided first theorem, and the telescope
`1/(i log i) ⩽ log log i − log log (i − 1)` (Brief 44). -/
theorem sum_prime_reciprocal_Ioc_le (Y N : ℕ) (hY : 2 ≤ Y) (hYN : Y ≤ N) :
    ∑ p ∈ (Ioc Y N).filter Nat.Prime, (1 : ℝ) / p ≤
      Real.log (Real.log N) - Real.log (Real.log Y) + 6 / Real.log Y := by
  let w : ℕ → ℝ := invLogN
  have hw : ∀ i, w i = (Real.log i)⁻¹ := fun i => rfl
  obtain ⟨k, rfl⟩ : ∃ k, N = Y + k := ⟨N - Y, by omega⟩
  -- the sum as an Abel sum
  have hlhs : ∑ p ∈ (Ioc Y (Y + k)).filter Nat.Prime, (1 : ℝ) / p =
      ∑ i ∈ Ioc Y (Y + k), (primeLogSum i - primeLogSum (i - 1)) * w i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi2 : 2 ≤ i := by have := (Finset.mem_Ioc.mp hi).1; omega
    rw [primeLogSum_sub i (by omega)]
    have hlog : Real.log i ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < i))).ne'
    have hi0 : (i : ℝ) ≠ 0 := by exact_mod_cast (by omega : i ≠ 0)
    split_ifs
    · rw [hw]; field_simp
    · simp
  rw [hlhs, abel_real]
  -- bounds on the partial sums
  have hBup : ∀ i : ℕ, 1 ≤ i → primeLogSum i ≤ Real.log i + Real.log 4 :=
    fun i hi => sum_primesLE_log_div_le_log_add_log4 i hi
  have hBlo : ∀ i : ℕ, 1 ≤ i → Real.log i - 3 ≤ primeLogSum i :=
    fun i hi => sum_primesLE_log_div_ge i hi
  have hlogpos : ∀ i : ℕ, 2 ≤ i → 0 < Real.log i := fun i hi =>
    Real.log_pos (by exact_mod_cast (by omega : 1 < i))
  have hdw : ∀ i : ℕ, 2 ≤ i → 0 ≤ w i - w (i + 1) := fun i hi => by
    have := inv_log_sub_inv_log_succ_nonneg hi
    rw [hw, show w (i + 1) = invLogN (i + 1) from rfl, invLogN_succ]; exact this
  -- the main sum
  have hmain : ∑ i ∈ Ioc Y (Y + k), primeLogSum i * (w i - w (i + 1)) ≤
      (Real.log (Real.log (Y + k : ℕ)) - Real.log (Real.log Y)) +
        Real.log 4 * (w (Y + 1) - w (Y + k + 1)) := by
    have hstep : ∀ i ∈ Ioc Y (Y + k), primeLogSum i * (w i - w (i + 1)) ≤
        (Real.log (Real.log i) - Real.log (Real.log (i - 1 : ℕ))) +
          Real.log 4 * (w i - w (i + 1)) := by
      intro i hi
      have hi3 : 3 ≤ i := by have := (Finset.mem_Ioc.mp hi).1; omega
      have h1 := mul_le_mul_of_nonneg_right (hBup i (by omega)) (hdw i (by omega))
      have h2 : Real.log i * (w i - w (i + 1)) ≤ 1 / (i * Real.log i) := by
        rw [hw, show w (i + 1) = invLogN (i + 1) from rfl, invLogN_succ]
        exact log_mul_diff_le_inv_mul_log (by omega)
      have h3 := inv_mul_log_le_loglog_diff hi3
      have hc : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [hc]
      rw [add_mul] at h1
      linarith
    refine le_trans (Finset.sum_le_sum hstep) ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have htel1 : ∑ i ∈ Ioc Y (Y + k),
        (Real.log (Real.log i) - Real.log (Real.log (i - 1 : ℕ))) =
          Real.log (Real.log (Y + k : ℕ)) - Real.log (Real.log Y) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      have hIoc : Ioc Y (Y + k) = Icc (Y + 1) (Y + k) := by
        ext i; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
      rw [hIoc, sum_Icc_backward_diff (Y + 1) (fun i => Real.log (Real.log i)) (by omega)]
      simp
    have htel2 : ∑ i ∈ Ioc Y (Y + k), (w i - w (i + 1)) = w (Y + 1) - w (Y + k + 1) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      have hIoc : Ioc Y (Y + k) = Icc (Y + 1) (Y + k) := by
        ext i; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
      rw [hIoc, sum_Icc_forward_diff (Y + 1) w (by omega)]
    rw [htel1, htel2]
  -- the boundary terms
  have hY0 : 0 < Real.log Y := hlogpos Y hY
  have hY1 : 0 < Real.log (Y + 1 : ℕ) := hlogpos (Y + 1) (by omega)
  have hN1 : 0 < Real.log (Y + k + 1 : ℕ) := hlogpos (Y + k + 1) (by omega)
  have hwY : w (Y + 1) = (Real.log (Y + 1 : ℕ))⁻¹ := hw _
  have hwN : w (Y + k + 1) = (Real.log (Y + k + 1 : ℕ))⁻¹ := hw _
  have hb1 : -(primeLogSum Y * w (Y + 1)) ≤ -(Real.log Y - 3) * w (Y + 1) := by
    have := hBlo Y (by omega)
    have hw0 : 0 ≤ w (Y + 1) := by rw [hwY]; positivity
    have := mul_le_mul_of_nonneg_right this hw0
    linarith
  have hb2 : primeLogSum (Y + k) * w (Y + k + 1) ≤
      (Real.log (Y + k : ℕ) + Real.log 4) * w (Y + k + 1) := by
    have hw0 : 0 ≤ w (Y + k + 1) := by rw [hwN]; positivity
    exact mul_le_mul_of_nonneg_right (hBup (Y + k) (by omega)) hw0
  -- log N/log(N + 1) ⩽ 1 and 1 − log Y/log(Y + 1) ⩽ 1/log(Y + 1)
  have hNle : Real.log (Y + k : ℕ) * w (Y + k + 1) ≤ 1 := by
    rw [hwN, ← div_eq_mul_inv, div_le_one hN1]
    exact Real.log_le_log (by exact_mod_cast (by omega : 0 < Y + k))
      (by exact_mod_cast (by omega : Y + k ≤ Y + k + 1))
  have hYle : 1 - Real.log Y * w (Y + 1) ≤ w (Y + 1) := by
    rw [hwY]
    have hY0' : (0 : ℝ) < Y := by exact_mod_cast (by omega : 0 < Y)
    have hd : Real.log (Y + 1 : ℕ) - Real.log Y ≤ 1 := by
      have hdiv : Real.log (Y + 1 : ℕ) - Real.log Y = Real.log (((Y + 1 : ℕ) : ℝ) / Y) :=
        (Real.log_div (by positivity) hY0'.ne').symm
      rw [hdiv]
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((Y + 1 : ℕ) : ℝ) / Y by positivity)
      have he : ((Y + 1 : ℕ) : ℝ) / Y - 1 = 1 / Y := by push_cast; field_simp; ring
      have h1Y : 1 / (Y : ℝ) ≤ 1 := by
        rw [div_le_one hY0']; exact_mod_cast (by omega : 1 ≤ Y)
      linarith
    rw [← div_eq_mul_inv]
    have h1 : 1 - Real.log Y / Real.log (Y + 1 : ℕ) =
        (Real.log (Y + 1 : ℕ) - Real.log Y) / Real.log (Y + 1 : ℕ) := by
      field_simp
    rw [h1, ← one_div]
    exact div_le_div_of_nonneg_right hd hY1.le
  -- the weight at Y + 1 is at most 1/log Y
  have hwYle : w (Y + 1) ≤ (Real.log Y)⁻¹ := by
    rw [hwY]
    exact inv_anti₀ hY0 (Real.log_le_log (by exact_mod_cast (by omega : 0 < Y))
      (by exact_mod_cast (by omega : Y ≤ Y + 1)))
  have hl4 : Real.log 4 < 2 := by
    have := Real.log_two_lt_d9
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [h4]; linarith
  have hl40 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hwN0 : 0 ≤ w (Y + k + 1) := by rw [hwN]; positivity
  have hwY0 : 0 ≤ w (Y + 1) := by rw [hwY]; positivity
  have hfin : (Real.log 4 + 4) * w (Y + 1) ≤ 6 / Real.log Y := by
    rw [div_eq_mul_inv]
    have : (Real.log 4 + 4) * w (Y + 1) ≤ 6 * w (Y + 1) := by nlinarith
    exact this.trans (mul_le_mul_of_nonneg_left hwYle (by norm_num))
  have hb2' : primeLogSum (Y + k) * w (Y + k + 1) ≤
      Real.log (Y + k : ℕ) * w (Y + k + 1) + Real.log 4 * w (Y + k + 1) := by
    rw [add_mul] at hb2; exact hb2
  have hb1' : -(primeLogSum Y * w (Y + 1)) ≤ -(Real.log Y * w (Y + 1)) + 3 * w (Y + 1) := by
    have : -(Real.log Y - 3) * w (Y + 1) = -(Real.log Y * w (Y + 1)) + 3 * w (Y + 1) := by ring
    rw [← this]; exact hb1
  have hsum : (Real.log 4 + 4) * w (Y + 1) = Real.log 4 * w (Y + 1) + 3 * w (Y + 1) + w (Y + 1) := by
    ring
  linarith [hmain, hb1', hb2', hNle, hYle, hfin, hsum]

/-! ### The density `1/(p − 1)`: the dimension condition and `V` -/

/-- `Σ_{Y < p ⩽ N} 1/(p − 2) ⩽ log log N − log log Y + 6/log Y + 2/(Y − 1)` for
`2 ⩽ Y ⩽ N`: `1/(p − 2) = 1/p + 2/(p(p − 2))`, and
`2/(p(p − 2)) ⩽ 2/(p − 2) − 2/(p − 1)` telescopes. -/
theorem sum_prime_inv_sub_two_le (Y N : ℕ) (hY : 2 ≤ Y) (hYN : Y ≤ N) :
    ∑ p ∈ (Ioc Y N).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 2) ≤
      Real.log (Real.log N) - Real.log (Real.log Y) + 6 / Real.log Y + 2 / ((Y : ℝ) - 1) := by
  have hM := sum_prime_reciprocal_Ioc_le Y N hY hYN
  set F : ℕ → ℝ := fun n => 2 / ((n : ℝ) - 2) with hF
  have hpt : ∀ n ∈ Ioc Y N, (1 : ℝ) / ((n : ℝ) - 2) ≤ 1 / n + (F n - F (n + 1)) := by
    intro n hn
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast (by have := (Finset.mem_Ioc.mp hn).1; omega)
    simp only [hF]
    push_cast
    have h1 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
    have h2 : (0 : ℝ) < (n : ℝ) + 1 - 2 := by linarith
    have h3 : (0 : ℝ) < n := by linarith
    have key : 1 / (n : ℝ) + (2 / ((n : ℝ) - 2) - 2 / ((n : ℝ) + 1 - 2)) - 1 / ((n : ℝ) - 2) =
        2 / ((n : ℝ) * ((n : ℝ) + 1 - 2) * ((n : ℝ) - 2)) := by
      field_simp; ring
    have : 0 ≤ 2 / ((n : ℝ) * ((n : ℝ) + 1 - 2) * ((n : ℝ) - 2)) := by positivity
    linarith
  have hsub : ∑ p ∈ (Ioc Y N).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 2) ≤
      ∑ p ∈ (Ioc Y N).filter Nat.Prime, ((1 : ℝ) / p + (F p - F (p + 1))) :=
    Finset.sum_le_sum fun p hp => hpt p (Finset.mem_filter.mp hp).1
  have hnn : ∀ n ∈ Ioc Y N, 0 ≤ F n - F (n + 1) := by
    intro n hn
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast (by have := (Finset.mem_Ioc.mp hn).1; omega)
    simp only [hF]; push_cast
    have h1 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
    rw [sub_nonneg]
    exact div_le_div_of_nonneg_left (by norm_num) h1 (by linarith)
  have htel : ∑ p ∈ (Ioc Y N).filter Nat.Prime, (F p - F (p + 1)) ≤ 2 / ((Y : ℝ) - 1) := by
    calc ∑ p ∈ (Ioc Y N).filter Nat.Prime, (F p - F (p + 1))
        ≤ ∑ n ∈ Ioc Y N, (F n - F (n + 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun n hn _ => hnn n hn)
      _ ≤ 2 / ((Y : ℝ) - 1) := by
          rcases Nat.eq_zero_or_pos (N - Y) with h0 | hk
          · have : Ioc Y N = ∅ := Finset.Ioc_eq_empty (by omega)
            rw [this, Finset.sum_empty]
            have : (0 : ℝ) < (Y : ℝ) - 1 := by
              have : (2 : ℝ) ≤ Y := by exact_mod_cast hY
              linarith
            positivity
          have hIoc : Ioc Y N = Icc (Y + 1) N := by
            ext i; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
          rw [hIoc, sum_Icc_forward_diff (Y + 1) F (by omega)]
          simp only [hF]; push_cast
          have hN1 : (0 : ℝ) < (N : ℝ) + 1 - 2 := by
            have : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
            linarith
          have : (0 : ℝ) ≤ 2 / ((N : ℝ) + 1 - 2) := by positivity
          have he : (Y : ℝ) + 1 - 2 = (Y : ℝ) - 1 := by ring
          rw [he]; linarith
  rw [Finset.sum_add_distrib] at hsub
  linarith

/-- The constant of the dimension condition: `C₀ = 22 e^{32}`. -/
def dimConst : ℝ := 22 * Real.exp 32

theorem dimConst_pos : 0 < dimConst := by unfold dimConst; positivity

/-- `(1 − 1/(p − 1))^{−1} = 1 + 1/(p − 2)` for real `p > 2`. -/
theorem inv_one_sub_inv_pred (p : ℝ) (hp : 2 < p) :
    (1 - 1 / (p - 1))⁻¹ = 1 + 1 / (p - 2) := by
  have h1 : p - 1 ≠ 0 := by linarith
  have h2 : p - 2 ≠ 0 := by linarith
  have h3 : 1 - 1 / (p - 1) = (p - 2) / (p - 1) := by field_simp; ring
  rw [h3, inv_div]
  field_simp
  ring

/-- `e^t ⩽ 1 + t e^t` for every real `t`. -/
theorem exp_le_one_add_mul_exp (t : ℝ) : Real.exp t ≤ 1 + t * Real.exp t := by
  have h := Real.add_one_le_exp (-t)
  have he : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos t
  nlinarith

/-- The dimension condition for `y₁ ⩾ 2`. -/
theorem prod_inv_one_sub_le_of_two_le (y₁ y₂ : ℝ) (h1 : 2 ≤ y₁) (h12 : y₁ ≤ y₂)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ y₁ < p ∧ (p : ℝ) ≤ y₂) :
    ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤
      (1 + dimConst / Real.log y₁) * (Real.log y₂ / Real.log y₁) := by
  set Y := ⌊y₁⌋₊ with hYdef
  set N := ⌊y₂⌋₊ with hNdef
  have hY2 : 2 ≤ Y := Nat.le_floor (by exact_mod_cast h1)
  have hYN : Y ≤ N := Nat.floor_le_floor h12
  have hYle : (Y : ℝ) ≤ y₁ := Nat.floor_le (by linarith)
  have hYlt : y₁ < (Y : ℝ) + 1 := Nat.lt_floor_add_one y₁
  have hNle : (N : ℝ) ≤ y₂ := Nat.floor_le (by linarith)
  have hYr : (2 : ℝ) ≤ Y := by exact_mod_cast hY2
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast (hY2.trans hYN)
  -- S sits inside the primes of (Y, N]
  have hSsub : S ⊆ (Ioc Y N).filter Nat.Prime := by
    intro p hp
    obtain ⟨hpp, hp1, hp2⟩ := hS p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨?_, Nat.le_floor hp2⟩, hpp⟩
    have : (Y : ℝ) < p := lt_of_le_of_lt hYle hp1
    exact_mod_cast this
  have hp2 : ∀ p ∈ S, (2 : ℝ) < p := fun p hp => lt_of_le_of_lt h1 (hS p hp).2.1
  -- the product as an exponential
  have hprod : ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤
      Real.exp (∑ p ∈ (Ioc Y N).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 2)) := by
    calc ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))⁻¹
        = ∏ p ∈ S, (1 + 1 / ((p : ℝ) - 2)) :=
          Finset.prod_congr rfl fun p hp => inv_one_sub_inv_pred p (hp2 p hp)
      _ ≤ ∏ p ∈ S, Real.exp (1 / ((p : ℝ) - 2)) := by
          refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
          · have := hp2 p hp
            have : (0 : ℝ) < (p : ℝ) - 2 := by linarith
            positivity
          · have := Real.add_one_le_exp (1 / ((p : ℝ) - 2)); linarith
      _ = Real.exp (∑ p ∈ S, (1 : ℝ) / ((p : ℝ) - 2)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (∑ p ∈ (Ioc Y N).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 2)) := by
          refine Real.exp_le_exp.mpr (Finset.sum_le_sum_of_subset_of_nonneg hSsub ?_)
          intro p hp _
          have : (2 : ℝ) < p := by
            have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
            have : (Y : ℝ) < p := by exact_mod_cast this
            linarith
          have : (0 : ℝ) < (p : ℝ) - 2 := by linarith
          positivity
  have hsum := sum_prime_inv_sub_two_le Y N hY2 hYN
  -- logarithms
  have hlY : 0 < Real.log Y := Real.log_pos (by linarith)
  have hly1 : 0 < Real.log y₁ := Real.log_pos (by linarith)
  have hlN : 0 < Real.log N := Real.log_pos (by linarith)
  have hly2 : 0 < Real.log y₂ := Real.log_pos (by linarith)
  have hlYy1 : Real.log Y ≤ Real.log y₁ := Real.log_le_log (by linarith) hYle
  have hly1Y1 : Real.log y₁ ≤ Real.log ((Y : ℝ) + 1) := Real.log_le_log (by linarith) hYlt.le
  have hY1sq : Real.log ((Y : ℝ) + 1) ≤ 2 * Real.log Y := by
    rw [← Real.log_rpow (by linarith)]
    exact Real.log_le_log (by linarith) (by norm_num; nlinarith)
  have hinvY : 1 / Real.log Y ≤ 2 / Real.log y₁ := by
    rw [div_le_div_iff₀ hlY hly1]; linarith
  -- log log y₁ − log log Y ⩽ 1/log Y
  have hll1 : Real.log (Real.log y₁) - Real.log (Real.log Y) ≤ 1 / Real.log Y := by
    rw [← Real.log_div hly1.ne' hlY.ne']
    have h := Real.log_le_sub_one_of_pos (show 0 < Real.log y₁ / Real.log Y by positivity)
    have hd : Real.log y₁ - Real.log Y ≤ 1 := by
      have : Real.log ((Y : ℝ) + 1) - Real.log Y ≤ 1 := by
        rw [← Real.log_div (by linarith) (by linarith)]
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((Y : ℝ) + 1) / Y by positivity)
        have he : ((Y : ℝ) + 1) / Y - 1 = 1 / Y := by field_simp; ring
        have : 1 / (Y : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith
      linarith
    have he : Real.log y₁ / Real.log Y - 1 = (Real.log y₁ - Real.log Y) / Real.log Y := by
      field_simp
    rw [he] at h
    exact h.trans (div_le_div_of_nonneg_right hd hlY.le)
  have hll2 : Real.log (Real.log N) ≤ Real.log (Real.log y₂) :=
    Real.log_le_log hlN (Real.log_le_log (by linarith) hNle)
  -- 2/(Y − 1) ⩽ 4/Y ⩽ 4/log Y
  have hYm : 2 / ((Y : ℝ) - 1) ≤ 4 / Real.log Y := by
    have hlYle : Real.log Y ≤ (Y : ℝ) - 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < Y by linarith); linarith
    rw [div_le_div_iff₀ (by linarith) hlY]; nlinarith
  have hexp : ∑ p ∈ (Ioc Y N).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 2) ≤
      Real.log (Real.log y₂ / Real.log y₁) + 22 / Real.log y₁ := by
    rw [Real.log_div hly2.ne' hly1.ne']
    have h6 : 6 / Real.log Y ≤ 12 / Real.log y₁ := by
      have := mul_le_mul_of_nonneg_left hinvY (show (0 : ℝ) ≤ 6 by norm_num)
      rw [mul_one_div, show (6 : ℝ) * (2 / Real.log y₁) = 12 / Real.log y₁ by ring] at this
      exact this
    have h4 : 4 / Real.log Y ≤ 8 / Real.log y₁ := by
      have := mul_le_mul_of_nonneg_left hinvY (show (0 : ℝ) ≤ 4 by norm_num)
      rw [mul_one_div, show (4 : ℝ) * (2 / Real.log y₁) = 8 / Real.log y₁ by ring] at this
      exact this
    have h22 : 2 / Real.log y₁ + 12 / Real.log y₁ + 8 / Real.log y₁ = 22 / Real.log y₁ := by
      ring
    linarith
  -- assemble
  set t := 22 / Real.log y₁ with ht
  have ht0 : 0 ≤ t := by positivity
  have ht32 : t ≤ 32 := by
    have hl2 : Real.log 2 ≤ Real.log y₁ := Real.log_le_log (by norm_num) h1
    have hl2v := Real.log_two_gt_d9
    rw [ht, div_le_iff₀ hly1]; linarith
  have hfin : Real.exp (Real.log (Real.log y₂ / Real.log y₁) + t) =
      (Real.log y₂ / Real.log y₁) * Real.exp t := by
    rw [Real.exp_add, Real.exp_log (by positivity)]
  have hexpt : Real.exp t ≤ 1 + dimConst / Real.log y₁ := by
    have h := exp_le_one_add_mul_exp t
    have : t * Real.exp t ≤ dimConst / Real.log y₁ := by
      unfold dimConst
      rw [ht, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hly1]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht32) (by norm_num)
    linarith
  calc ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))⁻¹
      ≤ Real.exp (Real.log (Real.log y₂ / Real.log y₁) + t) :=
        hprod.trans (Real.exp_le_exp.mpr hexp)
    _ = (Real.log y₂ / Real.log y₁) * Real.exp t := hfin
    _ ≤ (Real.log y₂ / Real.log y₁) * (1 + dimConst / Real.log y₁) :=
        mul_le_mul_of_nonneg_left hexpt (by positivity)
    _ = _ := by ring

/-- **The dimension condition** (GSM 203 Axiom 2, p. 187, with `κ = 1` and
`C = C₀ = 22 e^{32}`) for the density `ν(p)/p = 1/(p − 1)` on odd primes: for
`3/2 ⩽ y₁ ⩽ y₂` and any set `S` of odd primes in `(y₁, y₂]`,
`Π_{p∈S} (1 − 1/(p − 1))^{−1} ⩽ (1 + C₀/log y₁)(log y₂/log y₁)`.
Unconditional; the book's form exactly, for every finite set of odd primes. -/
theorem prod_inv_one_sub_le (y₁ y₂ : ℝ) (h1 : 3 / 2 ≤ y₁) (h12 : y₁ ≤ y₂)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ y₁ < p ∧ (p : ℝ) ≤ y₂) :
    ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤
      (1 + dimConst / Real.log y₁) * (Real.log y₂ / Real.log y₁) := by
  rcases le_or_gt 2 y₁ with h2 | h2
  · exact prod_inv_one_sub_le_of_two_le y₁ y₂ h2 h12 S fun p hp =>
      ⟨(hS p hp).1, (hS p hp).2.2.1, (hS p hp).2.2.2⟩
  have hly1 : 0 < Real.log y₁ := Real.log_pos (by linarith)
  have hly12 : Real.log y₁ ≤ Real.log y₂ := Real.log_le_log (by linarith) h12
  have hratio : 1 ≤ Real.log y₂ / Real.log y₁ := by rw [le_div_iff₀ hly1]; linarith
  have hfac : 1 ≤ 1 + dimConst / Real.log y₁ := by
    have := dimConst_pos; have : 0 ≤ dimConst / Real.log y₁ := by positivity
    linarith
  have hp3 : ∀ p ∈ S, 3 ≤ p := fun p hp => by
    have := (hS p hp).1.two_le; have := (hS p hp).2.1; omega
  rcases lt_or_ge y₂ 2 with hy2 | hy2
  · -- no odd prime fits below 2
    have hS0 : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp3 p hp
      have := (hS p hp).2.2.2
      linarith
    rw [hS0, Finset.prod_empty]
    nlinarith
  · have h := prod_inv_one_sub_le_of_two_le 2 y₂ le_rfl hy2 S fun p hp =>
      ⟨(hS p hp).1, by have : (3 : ℝ) ≤ p := by exact_mod_cast hp3 p hp
                       linarith, (hS p hp).2.2.2⟩
    have hl2 : Real.log y₁ ≤ Real.log 2 := Real.log_le_log (by linarith) h2.le
    have hl20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hly2 : 0 ≤ Real.log y₂ := Real.log_nonneg (by linarith)
    refine h.trans (mul_le_mul ?_ ?_ (by positivity) (by linarith))
    · have := dimConst_pos
      have : dimConst / Real.log 2 ≤ dimConst / Real.log y₁ :=
        div_le_div_of_nonneg_left this.le hly1 hl2
      linarith
    · exact div_le_div_of_nonneg_left hly2 hly1 hl2

/-- The constant of the lower bound for `V`: `c₀ = e^{−(6/log 2 + 2 − log log 2)}`. -/
def vConst : ℝ := Real.exp (-(6 / Real.log 2 + 2 - Real.log (Real.log 2)))

theorem vConst_pos : 0 < vConst := Real.exp_pos _

/-- **The lower bound for `V`.** For `N ⩾ 2`,
`Π_{2 < p ⩽ N} (1 − 1/(p − 1)) ⩾ c₀/log N`. Unconditional. -/
theorem prod_one_sub_ge (N : ℕ) (hN : 2 ≤ N) :
    vConst / Real.log N ≤ ∏ p ∈ (Ioc 2 N).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1)) := by
  set T := (Ioc 2 N).filter Nat.Prime
  have hp2 : ∀ p ∈ T, (2 : ℝ) < p := fun p hp => by
    have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    exact_mod_cast this
  have hpos : ∀ p ∈ T, 0 < 1 - 1 / ((p : ℝ) - 1) := fun p hp => by
    have := hp2 p hp
    have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    rw [sub_pos, div_lt_one h1]; linarith
  have hsum := sum_prime_inv_sub_two_le 2 N le_rfl hN
  have hlN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  -- the product of the inverses is at most exp of the sum
  have hinv : ∏ p ∈ T, (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤
      Real.exp (∑ p ∈ T, (1 : ℝ) / ((p : ℝ) - 2)) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
    · exact (inv_pos.mpr (hpos p hp)).le
    · rw [inv_one_sub_inv_pred p (hp2 p hp)]
      have := Real.add_one_le_exp (1 / ((p : ℝ) - 2)); linarith
  have hprodpos : 0 < ∏ p ∈ T, (1 - 1 / ((p : ℝ) - 1)) := Finset.prod_pos hpos
  rw [Finset.prod_inv_distrib] at hinv
  have hexp : Real.exp (∑ p ∈ T, (1 : ℝ) / ((p : ℝ) - 2)) ≤
      Real.log N * Real.exp (6 / Real.log 2 + 2 - Real.log (Real.log 2)) := by
    rw [← Real.exp_log hlN, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have : (2 : ℝ) / (((2 : ℕ) : ℝ) - 1) = 2 := by norm_num
    rw [this] at hsum
    simp only [Nat.cast_ofNat] at hsum
    linarith
  have key : 1 ≤ (∏ p ∈ T, (1 - 1 / ((p : ℝ) - 1))) *
      (Real.log N * Real.exp (6 / Real.log 2 + 2 - Real.log (Real.log 2))) := by
    have h := hinv.trans hexp
    rw [inv_le_iff_one_le_mul₀ hprodpos] at h
    linarith [mul_comm (∏ p ∈ T, (1 - 1 / ((p : ℝ) - 1)))
      (Real.log N * Real.exp (6 / Real.log 2 + 2 - Real.log (Real.log 2)))]
  unfold vConst
  rw [Real.exp_neg, div_le_iff₀ hlN]
  have he := Real.exp_pos (6 / Real.log 2 + 2 - Real.log (Real.log 2))
  have h := mul_le_mul_of_nonneg_right key (inv_nonneg.mpr he.le)
  have e : (∏ p ∈ T, (1 - 1 / ((p : ℝ) - 1))) *
      (Real.log N * Real.exp (6 / Real.log 2 + 2 - Real.log (Real.log 2))) *
        (Real.exp (6 / Real.log 2 + 2 - Real.log (Real.log 2)))⁻¹ =
      (∏ p ∈ T, (1 - 1 / ((p : ℝ) - 1))) * Real.log N := by
    field_simp
  rw [one_mul, e] at h
  exact h

end MertensTwoSided



end PsiQ2
