import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The explicit prime-reciprocal bound with leading constant exactly 1

This file proves `Σ_{p ≤ n} 1/p ≤ log log n + C` with leading coefficient exactly
`1` and explicit `C`, by the fully discrete elementary chain designed in
`docs/sg_mertens_refinement.md` §2. No integrals, no little-o machinery:

* step A: the exact swap `Σ_{k ≤ n} log k = Σ_{d ≤ n} Λ(d)·⌊n/d⌋`;
* step B: `Σ_{p ≤ n} (log p)/p ≤ log n + log 4` — leading constant exactly 1 from
  exact algebra, Chebyshev's explicit `θ(x) ≤ log 4 · x` inside the error only;
* steps C–E: exact discrete Abel summation, termwise substitution (coefficients
  positive), and the exact telescope `1/(k log k) ≤ log log k − log log (k−1)`.
-/

noncomputable section

open Nat Chebyshev Finset ArithmeticFunction

namespace PsiQ2

/-- **Step A — the exact swap identity.** `Σ_{k=1}^n log k = Σ_{d=1}^n Λ(d)·⌊n/d⌋`,
by termwise von Mangoldt expansion and a rectangular rearrangement. -/
theorem sum_log_eq_sum_vonMangoldt_mul_div (n : ℕ) :
    ∑ k ∈ Icc 1 n, Real.log k =
      ∑ d ∈ Icc 1 n, Λ d * ((n / d : ℕ) : ℝ) := by
  -- expand each `log k` over the divisors of `k`
  have hexpand : ∑ k ∈ Icc 1 n, Real.log k =
      ∑ k ∈ Icc 1 n, ∑ d ∈ k.divisors, Λ d := by
    apply Finset.sum_congr rfl
    intro k _
    exact (vonMangoldt_sum (n := k)).symm
  rw [hexpand]
  -- divisors of `k ∈ Icc 1 n` are exactly the `d ∈ Icc 1 n` dividing `k`
  have hrect : ∀ k ∈ Icc 1 n, ∑ d ∈ k.divisors, (Λ d : ℝ) =
      ∑ d ∈ Icc 1 n, if d ∣ k then Λ d else 0 := by
    intro k hk
    rw [mem_Icc] at hk
    rw [← Finset.sum_filter]
    congr 1
    ext d
    simp only [mem_filter, mem_divisors, mem_Icc]
    constructor
    · intro h
      rcases h with ⟨hdk, hkne⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdk (by omega)
      have hdle : d ≤ n := (Nat.le_of_dvd (by omega) hdk).trans hk.2
      exact ⟨⟨hdpos, hdle⟩, hdk⟩
    · intro h
      exact ⟨h.2, by omega⟩
  rw [Finset.sum_congr rfl hrect, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  -- inner sum: `#{k ∈ Icc 1 n : d ∣ k} = n / d` copies of `Λ d`
  rw [← Finset.sum_filter]
  have hcard : ((Icc 1 n).filter (fun k => d ∣ k)).card = n / d := by
    have h := Nat.Ioc_filter_dvd_card_eq_div n d
    have hsame : (Icc 1 n).filter (fun k => d ∣ k) = (Ioc 0 n).filter (fun k => d ∣ k) := by
      ext k
      simp only [mem_filter, mem_Icc, mem_Ioc]
      constructor
      · exact fun h => ⟨⟨by omega, h.1.2⟩, h.2⟩
      · exact fun h => ⟨⟨by omega, h.1.2⟩, h.2⟩
    rw [hsame]; exact h
  rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_comm]


/-- The real division `n/p` exceeds the natural division by less than one. -/
theorem real_div_le_nat_div_add_one (n p : ℕ) (hp : 0 < p) :
    (n : ℝ) / p ≤ ((n / p : ℕ) : ℝ) + 1 := by
  have hlt : n < (n / p + 1) * p := by
    have hmod := Nat.mod_add_div n p
    have hm : n % p < p := Nat.mod_lt n hp
    have hexpand : (n / p + 1) * p = p * (n / p) + p := by ring
    omega
  have hcast : (n : ℝ) < ((n / p + 1) * p : ℕ) := by exact_mod_cast hlt
  have hpp : (0 : ℝ) < p := by exact_mod_cast hp
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
  have hstrict : (n : ℝ) / p < ((n / p : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hpp]
    exact hcast
  exact hstrict.le

/-- **Step B** — `Σ_{p ≤ n} (log p)/p ≤ log n + log 4`, with leading constant
exactly `1`: the leading term is exact algebra; Chebyshev's explicit
`θ(x) ≤ log 4 · x` enters only the additive error. -/
theorem sum_primesLE_log_div_le_log_add_log4 (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ n.primesLE, Real.log p / p ≤ Real.log n + Real.log 4 := by
  -- the prime terms of the swap sum, rewritten by `Λ p = log p`
  have hdrop : ∑ p ∈ n.primesLE, Real.log p * ((n / p : ℕ) : ℝ) ≤
      ∑ d ∈ Icc 1 n, Λ d * ((n / d : ℕ) : ℝ) := by
    have hsub : n.primesLE ⊆ Icc 1 n := by
      intro p hp
      rw [mem_primesLE] at hp
      rw [mem_Icc]
      exact ⟨hp.2.pos, hp.1⟩
    have hterm : ∀ d ∈ Icc 1 n, d ∉ n.primesLE →
        0 ≤ Λ d * ((n / d : ℕ) : ℝ) := by
      intro d _ _
      exact mul_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)
    have heq : ∀ p ∈ n.primesLE, Real.log p * ((n / p : ℕ) : ℝ) =
        Λ p * ((n / p : ℕ) : ℝ) := by
      intro p hp
      rw [vonMangoldt_apply_prime (mem_primesLE.mp hp).2]
    rw [Finset.sum_congr rfl heq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub hterm
  -- the swap identity and the trivial termwise bound
  have hswap := sum_log_eq_sum_vonMangoldt_mul_div n
  have htriv : ∑ k ∈ Icc 1 n, Real.log k ≤ (n : ℝ) * Real.log n := by
    have hterm : ∀ k ∈ Icc 1 n, Real.log k ≤ Real.log n := by
      intro k hk
      rw [mem_Icc] at hk
      exact Real.log_le_log (by exact_mod_cast hk.1) (by exact_mod_cast hk.2)
    calc ∑ k ∈ Icc 1 n, Real.log k
        ≤ ∑ k ∈ Icc 1 n, Real.log n := Finset.sum_le_sum hterm
      _ = (n : ℝ) * Real.log n := by
          rw [Finset.sum_const, card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  -- the floor comparison, summed
  have hfloor : (n : ℝ) * ∑ p ∈ n.primesLE, Real.log p / p ≤
      ∑ p ∈ n.primesLE, Real.log p * ((n / p : ℕ) : ℝ) + ∑ p ∈ n.primesLE, Real.log p := by
    have hnre : (n : ℝ) * ∑ p ∈ n.primesLE, Real.log p / p =
        ∑ p ∈ n.primesLE, (n : ℝ) * (Real.log p / p) := Finset.mul_sum _ _ _
    rw [hnre]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (mem_primesLE.mp hp).2
    have hlpos : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_le)
    have hppos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hcmp := real_div_le_nat_div_add_one n p hpp.pos
    have hmul : Real.log p * ((n : ℝ) / p) ≤ Real.log p * (((n / p : ℕ) : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hcmp hlpos
    have heq : (n : ℝ) * (Real.log p / p) = Real.log p * ((n : ℝ) / p) := by ring
    rw [heq]
    calc Real.log p * ((n : ℝ) / p)
        ≤ Real.log p * (((n / p : ℕ) : ℝ) + 1) := hmul
      _ = Real.log p * ((n / p : ℕ) : ℝ) + Real.log p := by ring
  -- Chebyshev's explicit theta bound
  have htheta : ∑ p ∈ n.primesLE, Real.log p ≤ Real.log 4 * n := by
    rw [← theta_eq_sum_primesLE_log n]
    exact theta_le_log4_mul_x (Nat.cast_nonneg n)
  -- assembly: divide through by `n`
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hmain : (n : ℝ) * ∑ p ∈ n.primesLE, Real.log p / p ≤
      (n : ℝ) * (Real.log n + Real.log 4) := by
    calc (n : ℝ) * ∑ p ∈ n.primesLE, Real.log p / p
        ≤ ∑ p ∈ n.primesLE, Real.log p * ((n / p : ℕ) : ℝ) +
            ∑ p ∈ n.primesLE, Real.log p := hfloor
      _ ≤ ∑ d ∈ Icc 1 n, Λ d * ((n / d : ℕ) : ℝ) +
            ∑ p ∈ n.primesLE, Real.log p := add_le_add hdrop le_rfl
      _ = ∑ k ∈ Icc 1 n, Real.log k + ∑ p ∈ n.primesLE, Real.log p := by rw [hswap]
      _ ≤ (n : ℝ) * Real.log n + Real.log 4 * n := add_le_add htriv htheta
      _ = (n : ℝ) * (Real.log n + Real.log 4) := by ring
  exact le_of_mul_le_mul_left hmain hnpos

/-- The prime-indicator weight for Abel summation: `(log i)/i` at primes, `0` else. -/
private def sgW (i : ℕ) : ℝ := if i.Prime then Real.log i / i else 0

/-- Partial sums of the weight over `range (k+1)` are the `(log p)/p` prime sums. -/
theorem sum_range_sgW_eq (k : ℕ) :
    ∑ i ∈ range (k + 1), sgW i = ∑ p ∈ k.primesLE, Real.log p / p := by
  rw [primesLE_eq_filter_range k, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => rfl

/-- The reciprocal sum as a weighted sum over `Ioc 1 n`, matching the
`sum_Ioc_by_parts` left-hand side. -/
theorem sum_primesLE_reciprocal_eq_Ioc_weight (n : ℕ) :
    ∑ p ∈ n.primesLE, (1 : ℝ) / p =
      ∑ i ∈ Ioc 1 n, (Real.log i)⁻¹ * sgW i := by
  have hpt : ∀ i ∈ Ioc 1 n, (Real.log i)⁻¹ * sgW i =
      if i.Prime then (1 : ℝ) / i else 0 := by
    intro i hi
    rw [mem_Ioc] at hi
    by_cases hp : i.Prime
    · rw [sgW, ite_eq_left hp, ite_eq_left hp]
      have hli : Real.log i ≠ 0 := by
        have : (1 : ℝ) < i := by exact_mod_cast hp.one_lt
        exact (Real.log_pos this).ne'
      field_simp
    · rw [sgW, ite_eq_right hp, ite_eq_right hp, mul_zero]
  rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter]
  congr 1
  ext i
  constructor
  · intro h
    rw [mem_primesLE] at h
    rw [mem_filter]
    exact ⟨mem_Ioc.mpr ⟨h.2.one_lt, h.1⟩, h.2⟩
  · intro h
    rw [mem_filter] at h
    rw [mem_primesLE]
    exact ⟨(mem_Ioc.mp h.1).2, h.2⟩

/-- Forward-difference telescope over `Icc`: `Σ (F k − F (k+1)) = F a − F (b+1)`. -/
theorem sum_Icc_forward_diff (a : ℕ) (F : ℕ → ℝ) :
    ∀ {b}, a ≤ b → ∑ k ∈ Icc a b, (F k - F (k + 1)) = F a - F (b + 1) := by
  apply Nat.le_induction
  · rw [Icc_self, Finset.sum_singleton]
  · intro b _ ih
    rw [Finset.sum_Icc_succ_top (by omega) (f := fun k => F k - F (k + 1)), ih]
    ring

/-- Backward-difference telescope over `Icc`: `Σ (F k − F (k−1)) = F b − F (a−1)`. -/
theorem sum_Icc_backward_diff (a : ℕ) (F : ℕ → ℝ) :
    ∀ {b}, a ≤ b → ∑ k ∈ Icc a b, (F k - F (k - 1)) = F b - F (a - 1) := by
  apply Nat.le_induction
  · rw [Icc_self, Finset.sum_singleton]
  · intro b _ ih
    rw [Finset.sum_Icc_succ_top (by omega) (f := fun k => F k - F (k - 1)), ih]
    have h1b : b + 1 - 1 = b := by omega
    rw [h1b]
    ring

/-- The exact Abel decomposition of the prime reciprocal sum into boundary term
and weighted partial sums, by mathlib's `Finset.sum_Ioc_by_parts`. -/
theorem reciprocal_eq_boundary_add_weighted (n : ℕ) (hn : 2 ≤ n) :
    ∑ p ∈ n.primesLE, (1 : ℝ) / p =
      (∑ p ∈ n.primesLE, Real.log p / p) / Real.log n +
        ∑ i ∈ Ioc 1 (n - 1), (∑ p ∈ i.primesLE, Real.log p / p) *
          ((Real.log i)⁻¹ - (Real.log (i + 1))⁻¹) := by
  have hbpts := Finset.sum_Ioc_by_parts (fun i => (Real.log i)⁻¹) sgW
    (show 1 < n by omega)
  -- convert the weighted sum to smul form and unfold the three by-parts terms
  have hstart := sum_primesLE_reciprocal_eq_Ioc_weight n
  rw [hstart]
  have hsmul : ∀ i : ℕ, (Real.log i)⁻¹ * sgW i = (Real.log i)⁻¹ • sgW i :=
    fun i => (smul_eq_mul ((Real.log i)⁻¹) (sgW i)).symm
  rw [Finset.sum_congr rfl (fun i _ => hsmul i), hbpts]
  -- boundary term at `m+1 = 2` vanishes since `sgW 0 = sgW 1 = 0`
  have hzero : ∑ i ∈ range 2, sgW i = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [sgW, Nat.not_prime_zero, Nat.not_prime_one]
  rw [hzero, smul_zero, sub_zero]
  -- rewrite term A and flip the sign of term C
  have hA : (Real.log n)⁻¹ • ∑ i ∈ range (n + 1), sgW i =
      (∑ p ∈ n.primesLE, Real.log p / p) / Real.log n := by
    rw [smul_eq_mul, sum_range_sgW_eq, mul_comm, div_eq_mul_inv]
  rw [hA]
  have hW : ∑ i ∈ Ioc 1 (n - 1), (∑ p ∈ i.primesLE, Real.log p / p) *
        ((Real.log i)⁻¹ - (Real.log (i + 1))⁻¹) =
      -∑ i ∈ Ioc 1 (n - 1), ((Real.log (i + 1))⁻¹ - (Real.log i)⁻¹) •
        (∑ j ∈ range (i + 1), sgW j) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_eq_mul, sum_range_sgW_eq]
    ring
  rw [hW, sub_eq_add_neg]
  simp only [Nat.cast_add, Nat.cast_one]

/-- **Lemma E1** — the load-bearing discrete comparison, exact algebra only:
for `k ≥ 3`, `1/(k·log k) ≤ log log k − log log (k−1)`. -/
theorem inv_mul_log_le_loglog_diff {k : ℕ} (hk : 3 ≤ k) :
    1 / (k * Real.log k) ≤ Real.log (Real.log k) - Real.log (Real.log (k - 1)) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
  have hk3re : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k - 1 := by linarith
  have hkne : ((k : ℝ) - 1) ≠ 0 := hkpos.ne'
  have harg : (0 : ℝ) < 1 + 1 / (k - 1 : ℝ) := by
    have : (0 : ℝ) < 1 / (k - 1 : ℝ) := one_div_pos.mpr hkpos
    linarith
  have hlogk1 : (0 : ℝ) < Real.log (k - 1) := by
    apply Real.log_pos
    linarith [hk3re]
  have hlogk : (0 : ℝ) < Real.log k := Real.log_pos (by linarith)
  -- the master inequality `1 − 1/u ≤ log u` at two arguments
  have master : ∀ u : ℝ, 0 < u → 1 - u⁻¹ ≤ Real.log u := by
    intro u hu
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
    rw [Real.log_inv] at h
    linarith
  -- `log log k − log log (k−1) = log(log k / log(k−1))`
  have hdiv : Real.log (Real.log k) - Real.log (Real.log (k - 1)) =
      Real.log (Real.log k / Real.log (k - 1)) := by
    rw [Real.log_div hlogk.ne' hlogk1.ne']
  rw [hdiv]
  -- chain: `log(log k/log(k−1)) ≥ 1 − log(k−1)/log k = (log k − log(k−1))/log k`
  have step1 : 1 - (Real.log k / Real.log (k - 1))⁻¹ ≤
      Real.log (Real.log k / Real.log (k - 1)) :=
    master _ (div_pos hlogk hlogk1)
  have hinv : (Real.log k / Real.log (k - 1))⁻¹ = Real.log (k - 1) / Real.log k :=
    inv_div _ _
  rw [hinv] at step1
  -- `log k − log(k−1) = log(1 + 1/(k−1))` and `log(1+1/(k−1)) ≥ 1/k`
  have hlogdiff : Real.log k - Real.log (k - 1) = Real.log (1 + 1 / (k - 1 : ℝ)) := by
    have heq : (1 : ℝ) + 1 / (k - 1) = k / (k - 1) := by
      field_simp
      ; ring
    rw [heq, Real.log_div (by linarith : (k : ℝ) ≠ 0) hkne]
  have step2 : 1 / (k : ℝ) ≤ Real.log (1 + 1 / (k - 1 : ℝ)) := by
    have h := master ((1 : ℝ) + 1 / (k - 1 : ℝ)) harg
    have hinv2 : ((1 : ℝ) + 1 / (k - 1 : ℝ))⁻¹ = (k - 1) / k := by
      field_simp
      ; ring
    rw [hinv2] at h
    have h1sub : 1 - ((k : ℝ) - 1) / k = 1 / k := by
      have hk0 : (k : ℝ) ≠ 0 := by linarith
      field_simp
      ; ring
    linarith
  -- assemble
  have hchain : 1 / ((k : ℝ) * Real.log k) ≤
      1 - Real.log (k - 1) / Real.log k := by
    have heq2 : 1 - Real.log (k - 1) / Real.log k =
        (Real.log k - Real.log (k - 1)) / Real.log k := by
      field_simp
    rw [heq2, hlogdiff]
    have step3 : (1 / (k : ℝ)) / Real.log k ≤
        Real.log (1 + 1 / (k - 1 : ℝ)) / Real.log k := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right step2 (inv_nonneg.mpr hlogk.le)
    have heq3 : (1 / (k : ℝ)) / Real.log k = 1 / (k * Real.log k) := by
      rw [div_div]
    rw [heq3] at step3
    exact step3
  linarith [hchain, step1]

/-- The coefficients of the Abel decomposition are positive: `(log i)⁻¹` decreases. -/
theorem inv_log_sub_inv_log_succ_nonneg {i : ℕ} (hi : 2 ≤ i) :
    0 ≤ (Real.log i)⁻¹ - (Real.log (i + 1))⁻¹ := by
  have hli : (0 : ℝ) < Real.log i := by
    have : (1 : ℝ) < i := by exact_mod_cast (by omega : 1 < i)
    exact Real.log_pos this
  have hle : Real.log i ≤ Real.log (i + 1) := by
    apply Real.log_le_log (by exact_mod_cast (by omega : 0 < i))
    exact_mod_cast Nat.le_succ i
  have h1i : (1 : ℝ) / (Real.log (i + 1)) ≤ 1 / Real.log i :=
    one_div_le_one_div_of_le hli hle
  rw [one_div, one_div] at h1i
  exact sub_nonneg.mpr h1i

/-- The termwise main-sum comparison: `log i·cᵢ ≤ 1/(i·log i)` for `i ≥ 2`. -/
theorem log_mul_diff_le_inv_mul_log {i : ℕ} (hi : 2 ≤ i) :
    Real.log i * ((Real.log i)⁻¹ - (Real.log (i + 1))⁻¹) ≤ 1 / (i * Real.log i) := by
  have hi1 : (1 : ℝ) < i := by exact_mod_cast (by omega : 1 < i)
  have hli : (0 : ℝ) < Real.log i := Real.log_pos hi1
  have hli1 : (0 : ℝ) < Real.log (i + 1) := by
    apply Real.log_pos
    have : (1 : ℝ) < i + 1 := by linarith
    exact_mod_cast this
  have hipos : (0 : ℝ) < i := by linarith
  have hle : Real.log i ≤ Real.log (i + 1) := by
    apply Real.log_le_log hipos
    exact_mod_cast Nat.le_succ i
  -- exact algebra: the term equals `log(1 + 1/i)/log(i+1)`
  have hstep : Real.log i * ((Real.log i)⁻¹ - (Real.log (i + 1))⁻¹) =
      Real.log (1 + 1 / (i : ℝ)) / Real.log (i + 1) := by
    have hsplit : Real.log i * ((Real.log i)⁻¹ - (Real.log (i + 1))⁻¹) =
        1 - Real.log i / Real.log (i + 1) := by
      field_simp [hli.ne']
    have hnum : 1 - Real.log i / Real.log (i + 1) =
        (Real.log (i + 1) - Real.log i) / Real.log (i + 1) := by
      field_simp [hli1.ne']
    have hlogd : Real.log (i + 1) - Real.log i = Real.log (1 + 1 / (i : ℝ)) := by
      have hcast : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by norm_num
      have heq : (1 : ℝ) + 1 / i = ((i + 1 : ℕ) : ℝ) / i := by
        rw [hcast]
        field_simp [hipos.ne']
      rw [heq, Real.log_div (by positivity : ((i + 1 : ℕ) : ℝ) ≠ 0) hipos.ne']
      rw [hcast]
    rw [hsplit, hnum, hlogd]
  rw [hstep]
  -- numerator and denominator comparisons
  have hnumle : Real.log (1 + 1 / (i : ℝ)) ≤ 1 / i := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + 1/(i:ℝ) by positivity)
    have : (1 : ℝ) + 1 / i - 1 = 1 / i := by ring
    linarith
  have hinvle : (Real.log (i + 1))⁻¹ ≤ (Real.log i)⁻¹ := by
    have h := one_div_le_one_div_of_le hli hle
    rwa [one_div, one_div] at h
  have hii : (0 : ℝ) < 1 / (i : ℝ) := by positivity
  calc Real.log (1 + 1 / (i : ℝ)) / Real.log (i + 1)
      = Real.log (1 + 1 / (i : ℝ)) * (Real.log (i + 1))⁻¹ := by rw [div_eq_mul_inv]
    _ ≤ (1 / i) * (Real.log i)⁻¹ :=
        mul_le_mul hnumle hinvle (inv_nonneg.mpr hli1.le) hii.le
    _ = 1 / (i * Real.log i) := by ring

/-- **The explicit prime-reciprocal bound with leading constant exactly 1.**
Every step is exact finite algebra; the sole external quantitative inputs are
mathlib's von Mangoldt divisor identity and Chebyshev's explicit `θ(x) ≤ log 4·x`.
The constant is crude and unoptimized; the leading coefficient of `log log n` is
exactly `1`, which is the entire point. -/
theorem sum_primesLE_reciprocal_le_log_log_add (n : ℕ) (hn : 4 ≤ n) :
    ∑ p ∈ n.primesLE, (1 : ℝ) / p ≤
      Real.log (Real.log n) +
        (1 + Real.log 4 * (Real.log 2)⁻¹ +
          Real.log 2 * ((Real.log 2)⁻¹ - (Real.log 3)⁻¹) - Real.log (Real.log 2)) := by
  have hn1 : 1 ≤ n := by omega
  have hlognpos : (0 : ℝ) < Real.log n :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  -- the Abel decomposition
  have habel := reciprocal_eq_boundary_add_weighted n (by omega)
  -- the boundary term, from step B at `n`
  have hBn := sum_primesLE_log_div_le_log_add_log4 n hn1
  have hbnd : (∑ p ∈ n.primesLE, Real.log p / p) / Real.log n ≤
      1 + Real.log 4 * (Real.log n)⁻¹ := by
    have h1 : (∑ p ∈ n.primesLE, Real.log p / p) / Real.log n ≤
        (Real.log n + Real.log 4) / Real.log n := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hBn (inv_nonneg.mpr hlognpos.le)
    have h2 : (Real.log n + Real.log 4) / Real.log n = 1 + Real.log 4 * (Real.log n)⁻¹ := by
      field_simp [hlognpos.ne']
    rwa [h2] at h1
  -- convert the weighted range to `Icc 2 (n−1)` once
  have hconv : Ioc 1 (n - 1) = Icc 2 (n - 1) := by
    ext x
    rw [mem_Ioc, mem_Icc]
    omega
  -- termwise substitution of step B, coefficients positive
  have hsubst : ∑ i ∈ Ioc 1 (n - 1), (∑ p ∈ i.primesLE, Real.log p / p) *
        ((Real.log i)⁻¹ - (Real.log (i + 1))⁻¹) ≤
      ∑ i ∈ Icc 2 (n - 1), (Real.log i + Real.log 4) *
        ((Real.log i)⁻¹ - (Real.log (i + 1))⁻¹) := by
    rw [hconv]
    apply Finset.sum_le_sum
    intro i hi
    rw [mem_Icc] at hi
    have hci := inv_log_sub_inv_log_succ_nonneg hi.1
    have hBi := sum_primesLE_log_div_le_log_add_log4 i (by omega)
    exact mul_le_mul_of_nonneg_right hBi hci
  -- split into the `log i` part and the `log 4` part
  have hsplit : ∑ i ∈ Icc 2 (n - 1), (Real.log i + Real.log 4) *
        ((Real.log i)⁻¹ - (Real.log (i + 1))⁻¹) =
      (∑ i ∈ Icc 2 (n - 1), Real.log i * ((Real.log i)⁻¹ - (Real.log (i + 1))⁻¹)) +
        Real.log 4 * (∑ i ∈ Icc 2 (n - 1), ((Real.log i)⁻¹ - (Real.log (i + 1))⁻¹)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  -- the `log 4` part telescopes exactly
  have htele : ∑ i ∈ Icc 2 (n - 1), ((Real.log i)⁻¹ - (Real.log (i + 1))⁻¹) =
      (Real.log 2)⁻¹ - (Real.log n)⁻¹ := by
    have h := sum_Icc_forward_diff 2 (fun k => (Real.log k)⁻¹) (show 2 ≤ n - 1 by omega)
    have hnm : n - 1 + 1 = n := by omega
    rw [hnm] at h
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h
    exact h
  -- the main sum: split off `i = 2`, termwise comparison, exact telescope
  have hmainsplit : Icc 2 (n - 1) = insert 2 (Icc 3 (n - 1)) := by
    ext x
    rw [mem_insert, mem_Icc, mem_Icc]
    omega
  have h2notin : (2 : ℕ) ∉ Icc 3 (n - 1) := by
    rw [mem_Icc]
    omega
  have hmain : ∑ i ∈ Icc 2 (n - 1), Real.log i * ((Real.log i)⁻¹ - (Real.log (i + 1))⁻¹) ≤
      Real.log 2 * ((Real.log 2)⁻¹ - (Real.log 3)⁻¹) +
        (Real.log (Real.log (n - 1 : ℕ)) - Real.log (Real.log 2)) := by
    rw [hmainsplit, Finset.sum_insert h2notin]
    have htail : ∑ i ∈ Icc 3 (n - 1), Real.log i * ((Real.log i)⁻¹ - (Real.log (i + 1))⁻¹) ≤
        Real.log (Real.log (n - 1 : ℕ)) - Real.log (Real.log 2) := by
      calc ∑ i ∈ Icc 3 (n - 1), Real.log i * ((Real.log i)⁻¹ - (Real.log (i + 1))⁻¹)
          ≤ ∑ i ∈ Icc 3 (n - 1), 1 / (i * Real.log i) := by
            apply Finset.sum_le_sum
            intro i hi
            rw [mem_Icc] at hi
            exact log_mul_diff_le_inv_mul_log (by omega)
        _ ≤ ∑ i ∈ Icc 3 (n - 1),
              (Real.log (Real.log i) - Real.log (Real.log (i - 1 : ℕ))) := by
            apply Finset.sum_le_sum
            intro i hi
            rw [mem_Icc] at hi
            have hE1 := inv_mul_log_le_loglog_diff hi.1
            have hcast : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := Nat.cast_sub (by omega)
            rw [hcast]
            exact hE1
        _ = Real.log (Real.log (n - 1 : ℕ)) - Real.log (Real.log 2) := by
            have h := sum_Icc_backward_diff 3 (fun k => Real.log (Real.log k))
              (show 3 ≤ n - 1 by omega)
            have h32 : (3 : ℕ) - 1 = 2 := by omega
            rw [h32] at h
            exact h
    have hnum2 : Real.log (2:ℕ) * ((Real.log (2:ℕ))⁻¹ - (Real.log ((2:ℕ) + 1))⁻¹) =
        Real.log 2 * ((Real.log 2)⁻¹ - (Real.log 3)⁻¹) := by norm_num
    rw [hnum2]
    linarith [htail]
  -- `log log (n−1) ≤ log log n` by monotonicity
  have hll : Real.log (Real.log (n - 1 : ℕ)) ≤ Real.log (Real.log n) := by
    have hn1pos : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hcastle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.sub_le n 1
    have hin : Real.log (n - 1 : ℕ) ≤ Real.log n := Real.log_le_log hn1pos hcastle
    have hinner : (0 : ℝ) < Real.log (n - 1 : ℕ) := by
      apply Real.log_pos
      have : (3 : ℝ) ≤ (n - 1 : ℕ) := by exact_mod_cast (by omega : 3 ≤ n - 1)
      linarith
    exact Real.log_le_log hinner hin
  -- final assembly: everything is linear over the atoms, with the
  -- inverse-form constants cancelling exactly
  rw [habel]
  have hsplit' : ∑ i ∈ Icc 2 (n - 1), (Real.log i + Real.log 4) *
        ((Real.log i)⁻¹ - (Real.log (i + 1))⁻¹) =
      (∑ i ∈ Icc 2 (n - 1), Real.log i * ((Real.log i)⁻¹ - (Real.log (i + 1))⁻¹)) +
        Real.log 4 * ((Real.log 2)⁻¹ - (Real.log n)⁻¹) := by
    rw [hsplit, htele]
  linarith [hsubst, hsplit', hmain, hll, hbnd]

end PsiQ2
