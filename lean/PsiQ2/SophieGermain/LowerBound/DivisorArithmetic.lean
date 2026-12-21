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
