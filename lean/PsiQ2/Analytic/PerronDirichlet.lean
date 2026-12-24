import PsiQ2.Analytic.Perron
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Perron's formula for Dirichlet series (Brief 84, WS2)

The machine-checked content of Koukoulopoulos' Theorem 7.2 (GSM 203, stated on book p. 71;
proof pp. 78–80): for `f : ℕ → ℂ` with `|f(n)| ≤ C n^θ (1 + log n)^A` (`n ≥ 1`, `θ ≥ -1`), and
`x, T ≥ 2`, `α ≥ θ + 1 + 1/log x`,

  `Σ_{n ≤ x} f(n) = (1/2πi) ∫_{α-iT}^{α+iT} F(s) x^s/s ds + O(x^α (log x)^{A+1}/T + x^{α-1}(log x)^A)`,

with `F = LSeries f` and the implied constant depending only on `A` and `C`.

## The mapping to the book's statement

- The book's `(1/2πi)∫_{α-iT}^{α+iT} … ds` is written `(1/2π)∫_{-T}^{T} … dt` with
  `s = α + it`, the normalisation of `perronMean` in `Perron.lean` (Brief 61).
- The sum runs over `1 ≤ n ≤ ⌊x⌋`, so it includes `n = x` when `x` is an integer; the
  half-weight discrepancy at `n = x` is absorbed in the `x^{α-1}(log x)^A` term, as in the
  book.
- The constant is explicit: `K = C(172·4^A + 48(4(A+1))^A + 3^A)`, chosen before `f`,
  `x`, `T` and `α`. It does not depend on `θ`.
- The hypothesis `α ≥ θ + 1 + 1/log x` is used only through `n^{θ-α} ≤ n^{-1-δ}` with
  `δ = min(α - θ - 1, 1) ≥ 1/(2 log x)`; `θ ≥ -1` is used only to get `α > 0`.

## The proof (the book's, region by region)

1. **Interchange.** `F(s)x^s/s = Σ_n f(n)·(n/x)^{-s}/s` on `Re s = α`, and the finite
   integral is exchanged with the sum by `integral_tsum_of_summable_integral_norm`, the
   norms bounded by the summable `‖f(n)‖ n^{-α}` (`pd_mean_eq_tsum`).
2. **Pointwise.** For `n ≠ x` the truncated Perron lemma `perron_lemma` bounds the
   difference from the indicator by `2(n/x)^{-α}/max{1, T|log(n/x)|}`; at `n = x`,
   `|1 - perronMean 1 α T| ≤ 1` (`pd_diff_le`).
3. **Regions** (`pdErr_le_regions`): `|n - x| ≤ 1` (at most three terms);
   `1 < |n - x| ≤ x/2`, where `|log(n/x)| ≥ |n - x|/(2x)` and the harmonic-type bound
   `Σ 1/|n - ⌊x⌋| ≤ 2(1 + log M)` applies; `|n - x| > x/2`, where `|log(n/x)| ≥ 1/3`
   and the weight `n^{-1-δ}(1 + log n)^A` sums to `≤ 4(2(A+1))^A δ^{-A-1}`. The book's
   dyadic split of the middle range is replaced by the harmonic sum, which gives the same
   order.

Nothing is adapted from an external formalisation. Unconditional: these are inequalities
about general Dirichlet series and say nothing about primes by themselves.
-/

namespace PsiQ2
open Complex Real Filter Topology Set MeasureTheory

theorem pd_one_add_log_le (n ε : ℝ) (hn : 1 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    1 + Real.log n ≤ n ^ ε / ε := by
  have hn0 : 0 < n := by linarith
  have h1 : Real.log (n ^ ε) ≤ n ^ ε - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn0 ε)
  rw [Real.log_rpow hn0] at h1
  have h2 : Real.log n ≤ (n ^ ε - 1) / ε := by
    rw [le_div_iff₀ hε0]; linarith
  have h3 : 1 + (n ^ ε - 1) / ε ≤ n ^ ε / ε := by
    have e : 1 + (n ^ ε - 1) / ε = n ^ ε / ε + (1 - 1/ε) := by field_simp; ring
    have : 1 ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
    rw [e]; linarith
  linarith

/-- The telescoping step `η·(m+1)^{-1-η} ≤ m^{-η} - (m+1)^{-η}` for `m ≥ 1`. -/
theorem pd_rpow_step (m η : ℝ) (hm : 1 ≤ m) (hη : 0 < η) :
    η * (m + 1) ^ (-(1 + η)) ≤ m ^ (-η) - (m + 1) ^ (-η) := by
  have hm0 : 0 < m := by linarith
  have hm1 : 0 < m + 1 := by linarith
  have hq : 0 < (m + 1) / m := div_pos hm1 hm0
  -- log((m+1)/m) ≥ 1/(m+1)
  have hlog : 1 / (m + 1) ≤ Real.log ((m + 1) / m) := by
    have := Real.one_sub_inv_le_log_of_pos hq
    have e : 1 - ((m + 1) / m)⁻¹ = 1 / (m + 1) := by field_simp; ring
    linarith
  -- ((m+1)/m)^η ≥ 1 + η/(m+1)
  have hpow : 1 + η / (m + 1) ≤ ((m + 1) / m) ^ η := by
    rw [Real.rpow_def_of_pos hq]
    have := Real.add_one_le_exp (Real.log ((m + 1) / m) * η)
    have h2 : η / (m + 1) ≤ Real.log ((m + 1) / m) * η := by
      have := mul_le_mul_of_nonneg_right hlog hη.le
      calc η / (m + 1) = 1 / (m + 1) * η := by ring
        _ ≤ _ := this
    linarith
  -- m^{-η} = (m+1)^{-η} * ((m+1)/m)^η
  have hsplit : m ^ (-η) = (m + 1) ^ (-η) * ((m + 1) / m) ^ η := by
    rw [Real.div_rpow hm1.le hm0.le, Real.rpow_neg hm0.le, Real.rpow_neg hm1.le]
    have h1 : 0 < (m + 1) ^ η := Real.rpow_pos_of_pos hm1 η
    have h2 : 0 < m ^ η := Real.rpow_pos_of_pos hm0 η
    field_simp
  have hsub : (m + 1) ^ (-(1 + η)) = (m + 1) ^ (-η) / (m + 1) := by
    rw [show -(1 + η) = -η - 1 by ring, Real.rpow_sub_one hm1.ne']
  have hpos : 0 < (m + 1) ^ (-η) := Real.rpow_pos_of_pos hm1 _
  rw [hsplit, hsub]
  have := mul_le_mul_of_nonneg_left hpow hpos.le
  have e : (m + 1) ^ (-η) * (1 + η / (m + 1)) = (m + 1) ^ (-η) + η * ((m + 1) ^ (-η) / (m + 1)) := by
    field_simp
  linarith

/-- `Σ_{n=1}^{N} n^{-1-η} ≤ 1 + 1/η`, by telescoping. -/
theorem pd_sum_rpow_le (η : ℝ) (hη : 0 < η) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-(1 + η)) ≤ 1 + 1 / η := by
  have key : ∀ N : ℕ, 1 ≤ N →
      ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-(1 + η)) ≤ 1 + (1 - (N : ℝ) ^ (-η)) / η := by
    intro N hN
    induction N with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · norm_num
      · rw [Finset.sum_Icc_succ_top (by omega), ← Nat.cast_one]
        have ih' := ih hk
        have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
        have hs := pd_rpow_step (k : ℝ) η hk1 hη
        push_cast
        have e1 : (1 - ((k:ℝ) + 1) ^ (-η)) / η
            = (1 - (k:ℝ) ^ (-η)) / η + ((k:ℝ) ^ (-η) - ((k:ℝ) + 1) ^ (-η)) / η := by ring
        rw [e1]
        have h2 : ((k:ℝ) + 1) ^ (-(1 + η)) ≤ ((k:ℝ) ^ (-η) - ((k:ℝ) + 1) ^ (-η)) / η := by
          rw [le_div_iff₀ hη]; linarith
        linarith
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp; positivity
  · have := key N hN
    have hp : 0 ≤ (N : ℝ) ^ (-η) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have : (1 - (N : ℝ) ^ (-η)) / η ≤ 1 / η := by
      apply div_le_div_of_nonneg_right _ hη.le; linarith
    linarith

/-- The weight `n^{-1-δ}(1 + log n)^A` of the error sum. -/
noncomputable def pdWeight (δ A : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (-(1 + δ)) * (1 + Real.log n) ^ A

theorem pdWeight_nonneg (δ A : ℝ) (n : ℕ) : 0 ≤ pdWeight δ A n := by
  unfold pdWeight
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, Real.log_zero, add_zero, Real.one_rpow, mul_one]
    exact Real.rpow_nonneg le_rfl _
  · have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have : 0 ≤ 1 + Real.log n := by have := Real.log_nonneg hn1; linarith
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Real.rpow_nonneg this _)

theorem pdWeight_zero (δ A : ℝ) (hδ : 0 < δ) : pdWeight δ A 0 = 0 := by
  unfold pdWeight
  rw [Nat.cast_zero, Real.zero_rpow (by linarith), zero_mul]

/-- The pointwise comparison `n^{-1-δ}(1+log n)^A ≤ ε^{-A} n^{-1-δ/2}` with
`ε = δ/(2(A+1))`. -/
theorem pdWeight_le (δ A : ℝ) (hδ : 0 < δ) (hδ2 : δ ≤ 2) (hA : 0 ≤ A) (n : ℕ) (hn : 1 ≤ n) :
    pdWeight δ A n ≤ (2 * (A + 1) / δ) ^ A * (n : ℝ) ^ (-(1 + δ / 2)) := by
  unfold pdWeight
  set ε := δ / (2 * (A + 1)) with hεdef
  have hA1 : 0 < A + 1 := by linarith
  have hε0 : 0 < ε := div_pos hδ (by positivity)
  have hε1 : ε ≤ 1 := by
    rw [hεdef, div_le_one (by positivity)]; nlinarith
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hlog : 0 ≤ 1 + Real.log n := by have := Real.log_nonneg hn1; linarith
  have h1 : (1 + Real.log n) ^ A ≤ ((n:ℝ) ^ ε / ε) ^ A :=
    Real.rpow_le_rpow hlog (pd_one_add_log_le n ε hn1 hε0 hε1) hA
  have h2 : ((n:ℝ) ^ ε / ε) ^ A = (1 / ε) ^ A * (n:ℝ) ^ (ε * A) := by
    rw [Real.div_rpow (Real.rpow_nonneg hn0.le _) hε0.le, ← Real.rpow_mul hn0.le,
      Real.div_rpow zero_le_one hε0.le, Real.one_rpow]
    ring
  have hinv : 1 / ε = 2 * (A + 1) / δ := by rw [hεdef]; field_simp
  have hεA : ε * A ≤ δ / 2 := by
    rw [hεdef, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h3 : (n:ℝ) ^ (-(1 + δ)) * (n:ℝ) ^ (ε * A) ≤ (n:ℝ) ^ (-(1 + δ / 2)) := by
    rw [← Real.rpow_add hn0]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hp : 0 ≤ (n:ℝ) ^ (-(1 + δ)) := Real.rpow_nonneg hn0.le _
  have hc : 0 ≤ (1 / ε) ^ A := Real.rpow_nonneg (by positivity) _
  calc (n:ℝ) ^ (-(1 + δ)) * (1 + Real.log n) ^ A
      ≤ (n:ℝ) ^ (-(1 + δ)) * ((1 / ε) ^ A * (n:ℝ) ^ (ε * A)) := by
        rw [← h2]; exact mul_le_mul_of_nonneg_left h1 hp
    _ = (1 / ε) ^ A * ((n:ℝ) ^ (-(1 + δ)) * (n:ℝ) ^ (ε * A)) := by ring
    _ ≤ (1 / ε) ^ A * (n:ℝ) ^ (-(1 + δ / 2)) := mul_le_mul_of_nonneg_left h3 hc
    _ = _ := by rw [hinv]

/-- Partial sums of the weight: `Σ_{n < N} n^{-1-δ}(1+log n)^A ≤ 4(2(A+1))^A δ^{-A-1}`. -/
theorem pdWeight_sum_le (δ A : ℝ) (hδ : 0 < δ) (hδ2 : δ ≤ 2) (hA : 0 ≤ A) (N : ℕ) :
    ∑ n ∈ Finset.range N, pdWeight δ A n ≤ 4 * (2 * (A + 1)) ^ A * δ ^ (-(A + 1)) := by
  have hc : 0 ≤ (2 * (A + 1) / δ) ^ A := Real.rpow_nonneg (by positivity) _
  have hsub : Finset.range N ⊆ insert 0 (Finset.Icc 1 N) := by
    intro n hn
    rw [Finset.mem_range] at hn
    rw [Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0 : (0:ℕ) ∉ Finset.Icc 1 N := by simp
  calc ∑ n ∈ Finset.range N, pdWeight δ A n
      ≤ ∑ n ∈ insert 0 (Finset.Icc 1 N), pdWeight δ A n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => pdWeight_nonneg δ A n)
    _ = ∑ n ∈ Finset.Icc 1 N, pdWeight δ A n := by
        rw [Finset.sum_insert h0, pdWeight_zero δ A hδ, zero_add]
    _ ≤ ∑ n ∈ Finset.Icc 1 N, (2 * (A + 1) / δ) ^ A * (n : ℝ) ^ (-(1 + δ / 2)) := by
        apply Finset.sum_le_sum
        intro n hn
        rw [Finset.mem_Icc] at hn
        exact pdWeight_le δ A hδ hδ2 hA n hn.1
    _ = (2 * (A + 1) / δ) ^ A * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-(1 + δ / 2)) := by
        rw [Finset.mul_sum]
    _ ≤ (2 * (A + 1) / δ) ^ A * (1 + 1 / (δ / 2)) :=
        mul_le_mul_of_nonneg_left (pd_sum_rpow_le (δ / 2) (by linarith) N) hc
    _ ≤ (2 * (A + 1) / δ) ^ A * (4 / δ) := by
        apply mul_le_mul_of_nonneg_left _ hc
        have : 1 ≤ 2 / δ := by rw [le_div_iff₀ hδ]; linarith
        have e : 1 / (δ / 2) = 2 / δ := by field_simp
        rw [e]
        have e2 : (4:ℝ) / δ = 2 / δ + 2 / δ := by ring
        rw [e2]; linarith
    _ = 4 * (2 * (A + 1)) ^ A * δ ^ (-(A + 1)) := by
        rw [Real.div_rpow (by positivity) hδ.le, Real.rpow_neg hδ.le, Real.rpow_add hδ,
          Real.rpow_one]
        field_simp

/-- The weight is summable, with the same bound on its sum. -/
theorem pdWeight_summable (δ A : ℝ) (hδ : 0 < δ) (hδ2 : δ ≤ 2) (hA : 0 ≤ A) :
    Summable (pdWeight δ A) :=
  summable_of_sum_range_le (pdWeight_nonneg δ A) (pdWeight_sum_le δ A hδ hδ2 hA)

theorem pdWeight_tsum_le (δ A : ℝ) (hδ : 0 < δ) (hδ2 : δ ≤ 2) (hA : 0 ≤ A) :
    ∑' n, pdWeight δ A n ≤ 4 * (2 * (A + 1)) ^ A * δ ^ (-(A + 1)) :=
  Real.tsum_le_of_sum_range_le (pdWeight_nonneg δ A) (pdWeight_sum_le δ A hδ hδ2 hA)


/-- One term of the Dirichlet series against `x^s/s` is `f n` times the Perron integrand
at `y = n/x`. -/
theorem pd_term_mul_eq (f : ℕ → ℂ) (x : ℝ) (hx : 0 < x) (s : ℂ) (n : ℕ) (hn : n ≠ 0) :
    LSeries.term f s n * ((x:ℂ) ^ s / s) = f n * perronIntegrand ((n:ℝ) / x) s := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [LSeries.term_of_ne_zero hn]
  unfold perronIntegrand
  have hxc : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hnc : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  have hlogn : Complex.log (n:ℂ) = ((Real.log n : ℝ) : ℂ) := by
    rw [Complex.ofReal_log hn0.le]; simp
  have hlogx : Complex.log (x:ℂ) = ((Real.log x : ℝ) : ℂ) := by
    rw [Complex.ofReal_log hx.le]
  rw [Complex.cpow_def_of_ne_zero hxc, Complex.cpow_def_of_ne_zero hnc,
    Real.log_div hn0.ne' hx.ne', hlogn, hlogx, Complex.ofReal_sub]
  have e : Complex.exp (-s * ((Real.log n : ℂ) - (Real.log x : ℂ)))
      = Complex.exp ((Real.log x : ℂ) * s) / Complex.exp ((Real.log n : ℂ) * s) := by
    rw [← Complex.exp_sub]; ring_nf
  rw [e]
  have h1 : Complex.exp ((Real.log n : ℂ) * s) ≠ 0 := Complex.exp_ne_zero _
  field_simp

/-- The norm of `f n · y^{-s}/s` on the line `Re s = α`. -/
theorem pd_norm_term_le (c : ℂ) (y α t : ℝ) (hα : 0 < α) :
    ‖c * perronIntegrand y ((α:ℂ) + t * I)‖ ≤ ‖c‖ * (Real.exp (-α * Real.log y) / α) := by
  rw [norm_mul, perronIntegrand_norm_eq]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg c)
  have hre : ((α:ℂ) + t * I).re = α := by simp
  rw [hre]
  apply div_le_div_of_nonneg_left (Real.exp_nonneg _) hα (perron_vertical_norm_ge α t hα)

theorem pd_continuous_integrand (y α : ℝ) (hα : 0 < α) :
    Continuous fun t : ℝ => perronIntegrand y ((α:ℂ) + t * I) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hne : ((α:ℂ) + t * I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  exact (continuousAt_perronIntegrand y hne).comp (f := fun t : ℝ => (α:ℂ) + t * I) (by fun_prop)

/-- **The interchange.** If `Σ ‖f n‖ n^{-α}` converges, the truncated Perron integral of
`F(s)x^s/s` on `Re s = α`, in the `perronMean` normalisation, is the sum of `f n` times the
truncated Perron means at `y = n/x`. The interchange of the sum with the finite integral is
`integral_tsum_of_summable_integral_norm`, with the norms bounded by the summable
`‖f n‖ n^{-α}`. -/
theorem pd_mean_eq_tsum (f : ℕ → ℂ) (x α T : ℝ) (hx : 0 < x) (hα : 0 < α) (hT : 0 < T)
    (hS : Summable fun n : ℕ => if n = 0 then 0 else ‖f n‖ * Real.exp (-α * Real.log n)) :
    (∫ t in (-T)..T, LSeries f (α + t * I) * (x:ℂ) ^ ((α:ℂ) + t * I) / ((α:ℂ) + t * I))
        / (2 * Real.pi)
      = ∑' n : ℕ, (if n = 0 then 0 else f n * perronMean ((n:ℝ) / x) α T) := by
  set G : ℕ → ℝ → ℂ := fun n t =>
    if n = 0 then 0 else f n * perronIntegrand ((n:ℝ) / x) ((α:ℂ) + t * I) with hG
  -- pointwise expansion of the integrand
  have hpt : ∀ t : ℝ, LSeries f (α + t * I) * (x:ℂ) ^ ((α:ℂ) + t * I) / ((α:ℂ) + t * I)
      = ∑' n, G n t := by
    intro t
    rw [mul_div_assoc, LSeries, ← tsum_mul_right]
    congr 1
    funext n
    by_cases hn : n = 0
    · simp [hG, hn]
    · simp only [hG, hn, ite_false]
      exact pd_term_mul_eq f x hx _ n hn
  have hTle : -T ≤ T := by linarith
  -- integrability of each term
  have hcont : ∀ n, Continuous (G n) := by
    intro n
    by_cases hn : n = 0
    · simp only [hG, hn, ite_true]; exact continuous_const
    · simp only [hG, hn, ite_false]
      exact continuous_const.mul (pd_continuous_integrand _ α hα)
  have hint : ∀ n, Integrable (G n) (volume.restrict (Ioc (-T) T)) := by
    intro n
    exact ((hcont n).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  -- the norm integrals are summable
  have hbd : ∀ n, ∫ t in Ioc (-T) T, ‖G n t‖ ≤
      (2 * T * Real.exp (α * Real.log x) / α) *
        (if n = 0 then 0 else ‖f n‖ * Real.exp (-α * Real.log n)) := by
    intro n
    by_cases hn : n = 0
    · simp [hG, hn]
    rw [if_neg hn]
    have hn0 : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hpt2 : ∀ t ∈ Ioc (-T) T, ‖G n t‖ ≤
        ‖f n‖ * (Real.exp (-α * Real.log ((n:ℝ) / x)) / α) := by
      intro t _
      simp only [hG, hn, ite_false]
      exact pd_norm_term_le _ _ α t hα
    have hmono := setIntegral_mono_on ((hint n).norm) (integrableOn_const (by simp))
      measurableSet_Ioc hpt2
    refine hmono.trans (le_of_eq ?_)
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hTle, smul_eq_mul,
      Real.log_div hn0.ne' hx.ne']
    have e : Real.exp (-α * (Real.log n - Real.log x))
        = Real.exp (α * Real.log x) * Real.exp (-α * Real.log n) := by
      rw [← Real.exp_add]; ring_nf
    rw [e]
    field_simp
    ring
  have hsum : Summable fun n => ∫ t in Ioc (-T) T, ‖G n t‖ :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _)) hbd
      (hS.mul_left _)
  -- assemble
  rw [intervalIntegral.integral_congr (fun t _ => hpt t), intervalIntegral.integral_of_le hTle,
    ← integral_tsum_of_summable_integral_norm hint hsum, div_eq_mul_inv, ← tsum_mul_right]
  congr 1
  funext n
  by_cases hn : n = 0
  · simp [hG, hn]
  · simp only [hG, hn, ite_false]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hTle]
    unfold perronMean
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      exact mul_ne_zero two_ne_zero this
    ring


theorem pd_harmonic_eq (m : ℕ) : (harmonic m : ℝ) = ∑ i ∈ Finset.range m, 1 / ((i:ℝ) + 1) := by
  unfold harmonic
  push_cast
  simp [one_div]

/-- `Σ_{n < M, n ≠ k} 1/|n - k| ≤ 2(1 + log M)` for `k < M`. -/
theorem pd_sum_inv_dist_le (M k : ℕ) (hkM : k < M) :
    ∑ n ∈ Finset.range M, (if n = k then (0:ℝ) else 1 / |(n:ℝ) - k|) ≤ 2 * (1 + Real.log M) := by
  have hharm : (harmonic M : ℝ) ≤ 1 + Real.log M := harmonic_le_one_add_log M
  rw [pd_harmonic_eq] at hharm
  have hmono : ∀ m, m ≤ M → ∑ i ∈ Finset.range m, 1 / ((i:ℝ) + 1) ≤ 1 + Real.log M := by
    intro m hm
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm)
      (fun i _ _ => by positivity)) hharm
  rw [← Finset.sum_range_add_sum_Ico _ hkM.le]
  -- lower part
  have hlow : ∑ n ∈ Finset.range k, (if n = k then (0:ℝ) else 1 / |(n:ℝ) - k|)
      = ∑ i ∈ Finset.range k, 1 / ((i:ℝ) + 1) := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have hne : k - 1 - j ≠ k := by omega
    simp only [hne, ↓reduceIte]
    have hc : ((k - 1 - j : ℕ) : ℝ) = (k:ℝ) - 1 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    rw [hc]
    have e : (k:ℝ) - 1 - j - k = -((j:ℝ) + 1) := by ring
    rw [e, abs_neg, abs_of_pos (by positivity)]
  -- upper part
  have hup : ∑ n ∈ Finset.Ico k M, (if n = k then (0:ℝ) else 1 / |(n:ℝ) - k|)
      = ∑ i ∈ Finset.range (M - k - 1), 1 / ((i:ℝ) + 1) := by
    rw [Finset.sum_eq_sum_Ico_succ_bot hkM]
    simp only [↓reduceIte, zero_add]
    rw [Finset.sum_Ico_eq_sum_range]
    have e1 : M - (k + 1) = M - k - 1 := by omega
    rw [e1]
    apply Finset.sum_congr rfl
    intro j _
    have hne : k + 1 + j ≠ k := by omega
    simp only [hne, ↓reduceIte]
    push_cast
    have e : (k:ℝ) + 1 + j - k = (j:ℝ) + 1 := by ring
    rw [e, abs_of_pos (by positivity)]
  rw [hlow, hup]
  have h1 := hmono k hkM.le
  have h2 := hmono (M - k - 1) (by omega)
  linarith

/-! ### The error sum, region by region -/

theorem pd_log_facts (x : ℝ) (hx : 2 ≤ x) :
    Real.log 2 ≤ Real.log x ∧ (1:ℝ) ≤ 2 * Real.log x ∧ 0 < Real.log x := by
  have h2 := Real.log_two_gt_d9
  have hl : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  refine ⟨hl, by linarith, by linarith⟩

/-- Near `x` the logarithm is at least the relative distance: `|n - x|/(2x) ≤ |log(n/x)|`
for `x/2 ≤ n ≤ 2x`. -/
theorem pd_abs_log_ge_near (n x : ℝ) (hx : 0 < x) (hn1 : x / 2 ≤ n) (hn2 : n ≤ 2 * x) :
    |n - x| / (2 * x) ≤ |Real.log (n / x)| := by
  have hn0 : 0 < n := by linarith
  have hq : 0 < n / x := div_pos hn0 hx
  rcases le_or_gt x n with h | h
  · have hlog := Real.one_sub_inv_le_log_of_pos hq
    have e : 1 - (n / x)⁻¹ = (n - x) / n := by field_simp
    rw [e] at hlog
    have hnn : 0 ≤ (n - x) / n := div_nonneg (by linarith) hn0.le
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    calc (n - x) / (2 * x) ≤ (n - x) / n :=
          div_le_div_of_nonneg_left (by linarith) hn0 hn2
      _ ≤ _ := hlog
  · have hlog := Real.log_le_sub_one_of_pos hq
    have hneg : Real.log (n / x) < 0 := Real.log_neg hq (by rw [div_lt_one hx]; exact h)
    rw [abs_of_neg (by linarith), abs_of_neg hneg]
    have e : n / x - 1 = -((x - n) / x) := by field_simp; ring
    rw [e] at hlog
    calc -(n - x) / (2 * x) = (x - n) / (2 * x) := by ring
      _ ≤ (x - n) / x := div_le_div_of_nonneg_left (by linarith) hx (by linarith)
      _ ≤ -Real.log (n / x) := by linarith

/-- Far from `x` the logarithm is at least `1/3`. -/
theorem pd_abs_log_ge_far (n x : ℝ) (hx : 0 < x) (hn0 : 0 < n) (hfar : x / 2 < |n - x|) :
    1 / 3 ≤ |Real.log (n / x)| := by
  have hq : 0 < n / x := div_pos hn0 hx
  rcases le_or_gt x n with h | h
  · rw [abs_of_nonneg (by linarith)] at hfar
    have hlog := Real.one_sub_inv_le_log_of_pos hq
    have e : 1 - (n / x)⁻¹ = 1 - x / n := by field_simp
    rw [e] at hlog
    have hxn : x / n ≤ 2 / 3 := by rw [div_le_iff₀ hn0]; linarith
    rw [abs_of_nonneg (by linarith)]
    linarith
  · rw [abs_of_neg (by linarith)] at hfar
    have hlog := Real.log_le_sub_one_of_pos hq
    have hnx : n / x ≤ 1 / 2 := by rw [div_le_iff₀ hx]; linarith
    have hneg : Real.log (n / x) < 0 := Real.log_neg hq (by linarith)
    rw [abs_of_neg hneg]
    linarith

/-- In the middle range `1 < |n - x|`, the distance to `x` is at least half the distance to
`k = ⌊x⌋`, and `n ≠ k`. -/
theorem pd_inv_dist_le (n : ℕ) (x : ℝ) (hx : 0 ≤ x) (h1 : 1 < |(n:ℝ) - x|) :
    n ≠ ⌊x⌋₊ ∧ 1 / |(n:ℝ) - x| ≤ 2 * (1 / |(n:ℝ) - ⌊x⌋₊|) := by
  have hk1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have hk2 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  rcases le_or_gt x n with h | h
  · rw [abs_of_nonneg (by linarith)] at h1
    have hn2 : ⌊x⌋₊ + 2 ≤ n := by
      have : ((⌊x⌋₊ : ℕ) : ℝ) + 1 < n := by linarith
      exact_mod_cast this
    have hn2r : ((⌊x⌋₊ : ℕ) : ℝ) + 2 ≤ n := by exact_mod_cast hn2
    refine ⟨by omega, ?_⟩
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    have hpos : 0 < (n:ℝ) - ⌊x⌋₊ := by linarith
    have hnx' : (n:ℝ) - x ≠ 0 := by linarith
    calc 1 / ((n:ℝ) - x) = 2 / (2 * ((n:ℝ) - x)) := by field_simp
      _ ≤ 2 / ((n:ℝ) - ⌊x⌋₊) := div_le_div_of_nonneg_left (by norm_num) hpos (by linarith)
      _ = 2 * (1 / ((n:ℝ) - ⌊x⌋₊)) := by ring
  · rw [abs_of_neg (by linarith)] at h1
    have hn2 : n + 1 ≤ ⌊x⌋₊ := by
      apply Nat.le_floor
      push_cast; linarith
    have hn2r : (n:ℝ) + 1 ≤ ⌊x⌋₊ := by exact_mod_cast hn2
    refine ⟨by omega, ?_⟩
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
    have hpos : 0 < (⌊x⌋₊ : ℝ) - n := by linarith
    have hxn : 0 < x - n := by linarith
    have hxn' := hxn.ne'
    rw [neg_sub, neg_sub]
    calc 1 / (x - n) = 2 / (2 * (x - n)) := by field_simp
      _ ≤ 2 / ((⌊x⌋₊ : ℝ) - n) := div_le_div_of_nonneg_left (by norm_num) hpos (by linarith)
      _ = 2 * (1 / ((⌊x⌋₊ : ℝ) - n)) := by ring

/-- The error weight `n^{-1-δ}(1 + log n)^A / max{1, T|log(n/x)|}` of the proof of
Theorem 7.2 (GSM 203 p. 79, the sum `E`). -/
noncomputable def pdErr (δ A x T : ℝ) (n : ℕ) : ℝ :=
  pdWeight δ A n / max 1 (T * |Real.log ((n:ℝ) / x)|)

theorem pdErr_nonneg (δ A x T : ℝ) (n : ℕ) : 0 ≤ pdErr δ A x T n :=
  div_nonneg (pdWeight_nonneg δ A n) (le_trans zero_le_one (le_max_left _ _))

theorem pdErr_le_weight (δ A x T : ℝ) (n : ℕ) : pdErr δ A x T n ≤ pdWeight δ A n :=
  div_le_self (pdWeight_nonneg δ A n) (le_max_left _ _)

/-- Near `x`, the weight is at most `(2/x)(4 log x)^A`. -/
theorem pdWeight_le_near (δ A x : ℝ) (hδ : 0 ≤ δ) (hA : 0 ≤ A) (hx : 2 ≤ x) (n : ℕ)
    (hn1 : x / 2 ≤ n) (hn2 : (n:ℝ) ≤ 2 * x) :
    pdWeight δ A n ≤ 2 / x * (4 * Real.log x) ^ A := by
  obtain ⟨hl2, hl1, hl0⟩ := pd_log_facts x hx
  have hx0 : 0 < x := by linarith
  have hn0 : (0:ℝ) < n := by linarith
  have hn1' : (1:ℝ) ≤ n := by linarith
  unfold pdWeight
  have h1 : (n:ℝ) ^ (-(1 + δ)) ≤ 2 / x := by
    calc (n:ℝ) ^ (-(1 + δ)) ≤ (n:ℝ) ^ (-1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1' (by linarith)
      _ = 1 / n := by rw [Real.rpow_neg_one, one_div]
      _ ≤ 2 / x := by rw [div_le_div_iff₀ hn0 hx0]; linarith
  have hlogn : 0 ≤ 1 + Real.log n := by have := Real.log_nonneg hn1'; linarith
  have h2 : 1 + Real.log n ≤ 4 * Real.log x := by
    have h3 : Real.log n ≤ Real.log (2 * x) := Real.log_le_log hn0 hn2
    rw [Real.log_mul (by norm_num) hx0.ne'] at h3
    have := Real.log_two_gt_d9
    linarith
  have h4 : (1 + Real.log n) ^ A ≤ (4 * Real.log x) ^ A := Real.rpow_le_rpow hlogn h2 hA
  have h5 : 0 ≤ (1 + Real.log n) ^ A := Real.rpow_nonneg hlogn _
  calc (n:ℝ) ^ (-(1 + δ)) * (1 + Real.log n) ^ A ≤ 2 / x * (1 + Real.log n) ^ A :=
        mul_le_mul_of_nonneg_right h1 h5
    _ ≤ 2 / x * (4 * Real.log x) ^ A := mul_le_mul_of_nonneg_left h4 (by positivity)

/-- The pointwise three-region bound on the error weight. -/
theorem pdErr_le_regions (δ A x T : ℝ) (hδ : 0 < δ) (hA : 0 ≤ A) (hx : 2 ≤ x) (hT : 0 < T)
    (n : ℕ) :
    pdErr δ A x T n ≤
      (if |(n:ℝ) - x| ≤ 1 then 2 / x * (4 * Real.log x) ^ A else 0)
      + (if 1 < |(n:ℝ) - x| ∧ |(n:ℝ) - x| ≤ x / 2 then
          8 * (4 * Real.log x) ^ A / T * (if n = ⌊x⌋₊ then 0 else 1 / |(n:ℝ) - ⌊x⌋₊|) else 0)
      + 3 / T * pdWeight δ A n := by
  obtain ⟨hl2, hl1, hl0⟩ := pd_log_facts x hx
  have hx0 : 0 < x := by linarith
  have hc0 : 0 ≤ 2 / x * (4 * Real.log x) ^ A :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
  have hc1 : 0 ≤ (4 * Real.log x) ^ A := Real.rpow_nonneg (by positivity) _
  have he1 : 0 ≤ (if |(n:ℝ) - x| ≤ 1 then 2 / x * (4 * Real.log x) ^ A else 0) := by
    split_ifs <;> simp [hc0]
  have he2 : 0 ≤ (if 1 < |(n:ℝ) - x| ∧ |(n:ℝ) - x| ≤ x / 2 then
          8 * (4 * Real.log x) ^ A / T * (if n = ⌊x⌋₊ then 0 else 1 / |(n:ℝ) - ⌊x⌋₊|) else 0) := by
    split_ifs <;> positivity
  have he3 : 0 ≤ 3 / T * pdWeight δ A n := mul_nonneg (by positivity) (pdWeight_nonneg δ A n)
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · have : pdErr δ A x T 0 = 0 := by unfold pdErr; rw [pdWeight_zero δ A hδ, zero_div]
    rw [this]; linarith
  have hn0 : (0:ℝ) < n := by exact_mod_cast hnpos
  by_cases hr1 : |(n:ℝ) - x| ≤ 1
  · rw [if_pos hr1]
    have hab := abs_le.mp hr1
    have hw := pdWeight_le_near δ A x hδ.le hA hx n (by linarith) (by linarith)
    have := pdErr_le_weight δ A x T n
    linarith
  rw [if_neg hr1]
  push_neg at hr1
  by_cases hr2 : |(n:ℝ) - x| ≤ x / 2
  · rw [if_pos ⟨hr1, hr2⟩]
    have hab := abs_le.mp hr2
    obtain ⟨hnk, hinv⟩ := pd_inv_dist_le n x hx0.le hr1
    rw [if_neg hnk]
    have hw := pdWeight_le_near δ A x hδ.le hA hx n (by linarith) (by linarith)
    have hlog := pd_abs_log_ge_near n x hx0 (by linarith) (by linarith)
    have hd0 : 0 < |(n:ℝ) - x| := by linarith
    have hden : T * (|(n:ℝ) - x| / (2 * x)) ≤ max 1 (T * |Real.log ((n:ℝ) / x)|) :=
      le_trans (mul_le_mul_of_nonneg_left hlog hT.le) (le_max_right _ _)
    have hdpos : 0 < T * (|(n:ℝ) - x| / (2 * x)) := by positivity
    have step1 : pdErr δ A x T n ≤ pdWeight δ A n / (T * (|(n:ℝ) - x| / (2 * x))) :=
      div_le_div_of_nonneg_left (pdWeight_nonneg δ A n) hdpos hden
    have step2 : pdWeight δ A n / (T * (|(n:ℝ) - x| / (2 * x)))
        ≤ 2 / x * (4 * Real.log x) ^ A / (T * (|(n:ℝ) - x| / (2 * x))) :=
      div_le_div_of_nonneg_right hw hdpos.le
    have step3 : 2 / x * (4 * Real.log x) ^ A / (T * (|(n:ℝ) - x| / (2 * x)))
        = 4 * (4 * Real.log x) ^ A / T * (1 / |(n:ℝ) - x|) := by
      field_simp; ring
    have step4 : 4 * (4 * Real.log x) ^ A / T * (1 / |(n:ℝ) - x|)
        ≤ 8 * (4 * Real.log x) ^ A / T * (1 / |(n:ℝ) - ⌊x⌋₊|) := by
      have hk : 0 ≤ 4 * (4 * Real.log x) ^ A / T := by positivity
      calc 4 * (4 * Real.log x) ^ A / T * (1 / |(n:ℝ) - x|)
          ≤ 4 * (4 * Real.log x) ^ A / T * (2 * (1 / |(n:ℝ) - ⌊x⌋₊|)) :=
            mul_le_mul_of_nonneg_left hinv hk
        _ = _ := by ring
    linarith
  · rw [if_neg (fun h => hr2 h.2)]
    push_neg at hr2
    have hlog := pd_abs_log_ge_far n x hx0 hn0 hr2
    have hden : T / 3 ≤ max 1 (T * |Real.log ((n:ℝ) / x)|) :=
      le_trans (by nlinarith) (le_max_right _ _)
    have step : pdErr δ A x T n ≤ pdWeight δ A n / (T / 3) :=
      div_le_div_of_nonneg_left (pdWeight_nonneg δ A n) (by positivity) hden
    have e : pdWeight δ A n / (T / 3) = 3 / T * pdWeight δ A n := by field_simp
    linarith

/-! ### The pointwise difference -/

/-- The coefficient hypothesis against the line `Re s = α`: `‖f n‖ n^{-α} ≤ C·pdWeight`. -/
theorem pd_coef_le (C θ A α δ : ℝ) (hC : 0 ≤ C) (hδ : δ ≤ α - θ - 1) (f : ℕ → ℂ) (n : ℕ)
    (hn : 1 ≤ n) (hf : ‖f n‖ ≤ C * (n:ℝ) ^ θ * (1 + Real.log n) ^ A) :
    ‖f n‖ * Real.exp (-α * Real.log n) ≤ C * pdWeight δ A n := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have he : Real.exp (-α * Real.log n) = (n:ℝ) ^ (-α) := by
    rw [Real.rpow_def_of_pos hn0]; ring_nf
  have hlog : 0 ≤ (1 + Real.log n) ^ A :=
    Real.rpow_nonneg (by have := Real.log_nonneg hn1; linarith) _
  have hp : (n:ℝ) ^ θ * (n:ℝ) ^ (-α) ≤ (n:ℝ) ^ (-(1 + δ)) := by
    rw [← Real.rpow_add hn0]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  rw [he]
  unfold pdWeight
  calc ‖f n‖ * (n:ℝ) ^ (-α) ≤ C * (n:ℝ) ^ θ * (1 + Real.log n) ^ A * (n:ℝ) ^ (-α) :=
        mul_le_mul_of_nonneg_right hf (Real.rpow_nonneg hn0.le _)
    _ = C * (1 + Real.log n) ^ A * ((n:ℝ) ^ θ * (n:ℝ) ^ (-α)) := by ring
    _ ≤ C * (1 + Real.log n) ^ A * (n:ℝ) ^ (-(1 + δ)) :=
        mul_le_mul_of_nonneg_left hp (mul_nonneg hC hlog)
    _ = C * ((n:ℝ) ^ (-(1 + δ)) * (1 + Real.log n) ^ A) := by ring

/-- `1 - perronMean 1 α T` has norm at most `1`. -/
theorem pd_one_sub_mean_one_le (α T : ℝ) (hα : 0 < α) (hT : 1 ≤ T) :
    ‖1 - perronMean 1 α T‖ ≤ 1 := by
  have h := perronMean_one_sub_half_eq α T hα (by linarith)
  have e : 1 - perronMean 1 α T = (((1/2 + Real.arctan (α / T) / Real.pi : ℝ)) : ℂ) := by
    have : perronMean 1 α T = 1/2 - ((Real.arctan (α / T) / Real.pi : ℝ) : ℂ) := by
      linear_combination h
    rw [this]; push_cast; ring
  rw [e, Complex.norm_real, Real.norm_eq_abs]
  have hpos : 0 < Real.arctan (α / T) := Real.arctan_pos.mpr (div_pos hα (by linarith))
  have hlt : Real.arctan (α / T) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hpi := Real.pi_pos
  have h1 : Real.arctan (α / T) / Real.pi < 1 / 2 := by
    rw [div_lt_iff₀ hpi]; linarith
  have h2 : 0 < Real.arctan (α / T) / Real.pi := div_pos hpos hpi
  rw [abs_of_pos (by linarith)]
  linarith

/-- **The pointwise difference.** For `n ≥ 1`, the indicator of `n ≤ x` minus the truncated
Perron mean at `n/x`, weighted by `f n`, is bounded by the error weight, plus a half-term at
`n = x`. -/
theorem pd_diff_le (C θ A α δ x T : ℝ) (hC : 0 ≤ C) (hδ : δ ≤ α - θ - 1) (hδ0 : 0 < δ)
    (hx : 2 ≤ x) (hT : 1 ≤ T) (hα : 0 < α) (f : ℕ → ℂ) (n : ℕ) (hn : 1 ≤ n)
    (hf : ‖f n‖ ≤ C * (n:ℝ) ^ θ * (1 + Real.log n) ^ A) :
    ‖(if n ≤ ⌊x⌋₊ then f n else 0) - f n * perronMean ((n:ℝ) / x) α T‖ ≤
      2 * C * x ^ α * pdErr δ A x T n
        + (if n = ⌊x⌋₊ then C * x ^ (α - 1) * (1 + Real.log x) ^ A else 0) := by
  have hx0 : 0 < x := by linarith
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hE : 0 ≤ 2 * C * x ^ α * pdErr δ A x T n :=
    mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hx0.le _)) (pdErr_nonneg _ _ _ _ _)
  by_cases hnx : (n:ℝ) = x
  · -- the half term
    have hfl : n = ⌊x⌋₊ := by rw [← hnx, Nat.floor_natCast]
    have hle : n ≤ ⌊x⌋₊ := hfl.le
    rw [if_pos hle, if_pos hfl, hnx, div_self hx0.ne']
    have e : f n - f n * perronMean 1 α T = f n * (1 - perronMean 1 α T) := by ring
    rw [e, norm_mul]
    have h1 := pd_one_sub_mean_one_le α T hα hT
    have h2 : ‖f n‖ ≤ C * x ^ (α - 1) * (1 + Real.log x) ^ A := by
      rw [← hnx]
      refine hf.trans ?_
      have hlog : 0 ≤ (1 + Real.log n) ^ A :=
        Real.rpow_nonneg (by have := Real.log_nonneg hn1; linarith) _
      apply mul_le_mul_of_nonneg_right _ hlog
      apply mul_le_mul_of_nonneg_left _ hC
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    calc ‖f n‖ * ‖1 - perronMean 1 α T‖ ≤ ‖f n‖ * 1 :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ ≤ _ := by linarith
  · -- the Perron lemma at `y = n/x ≠ 1`
    have hy0 : 0 < (n:ℝ) / x := div_pos hn0 hx0
    have hy1 : (n:ℝ) / x ≠ 1 := by
      intro h; apply hnx; field_simp at h; linarith
    have hP := perron_lemma ((n:ℝ) / x) α T hy0 hy1 hα hT
    have hind : (if n ≤ ⌊x⌋₊ then f n else 0)
        = f n * (if (n:ℝ) / x < 1 then 1 else 0) := by
      by_cases hle : n ≤ ⌊x⌋₊
      · have hnle : (n:ℝ) ≤ x := (Nat.le_floor_iff hx0.le).mp hle
        have hlt : (n:ℝ) / x < 1 := by
          rw [div_lt_one hx0]; exact lt_of_le_of_ne hnle hnx
        rw [if_pos hle, if_pos hlt, mul_one]
      · have hnle : ¬ (n:ℝ) ≤ x := fun h => hle ((Nat.le_floor_iff hx0.le).mpr h)
        have hlt : ¬ (n:ℝ) / x < 1 := by
          rw [div_lt_one hx0]; intro h; exact hnle h.le
        rw [if_neg hle, if_neg hlt, mul_zero]
    rw [hind]
    have e : f n * (if (n:ℝ) / x < 1 then (1:ℂ) else 0) - f n * perronMean ((n:ℝ) / x) α T
        = -(f n * (perronMean ((n:ℝ) / x) α T - (if (n:ℝ) / x < 1 then 1 else 0))) := by ring
    rw [e, norm_neg, norm_mul]
    have hexp : Real.exp (-α * Real.log ((n:ℝ) / x))
        = x ^ α * Real.exp (-α * Real.log n) := by
      rw [Real.log_div hn0.ne' hx0.ne', Real.rpow_def_of_pos hx0, ← Real.exp_add]; ring_nf
    have hmax : 0 < max 1 (T * |Real.log ((n:ℝ) / x)|) :=
      lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hcoef := pd_coef_le C θ A α δ hC hδ f n hn hf
    have hbd : ‖f n‖ * ‖perronMean ((n:ℝ) / x) α T - (if (n:ℝ) / x < 1 then 1 else 0)‖
        ≤ 2 * C * x ^ α * pdErr δ A x T n := by
      calc ‖f n‖ * ‖perronMean ((n:ℝ) / x) α T - (if (n:ℝ) / x < 1 then 1 else 0)‖
          ≤ ‖f n‖ * (2 * Real.exp (-α * Real.log ((n:ℝ) / x)) /
              max 1 (T * |Real.log ((n:ℝ) / x)|)) :=
            mul_le_mul_of_nonneg_left hP (norm_nonneg _)
        _ = 2 * x ^ α * (‖f n‖ * Real.exp (-α * Real.log n)) /
              max 1 (T * |Real.log ((n:ℝ) / x)|) := by rw [hexp]; ring
        _ ≤ 2 * x ^ α * (C * pdWeight δ A n) / max 1 (T * |Real.log ((n:ℝ) / x)|) := by
            apply div_le_div_of_nonneg_right _ hmax.le
            exact mul_le_mul_of_nonneg_left hcoef (by positivity)
        _ = 2 * C * x ^ α * pdErr δ A x T n := by unfold pdErr; ring
    have hite : 0 ≤ (if n = ⌊x⌋₊ then C * x ^ (α - 1) * (1 + Real.log x) ^ A else 0) := by
      split_ifs
      · have : 0 ≤ 1 + Real.log x := by have := Real.log_nonneg (by linarith : (1:ℝ) ≤ x); linarith
        exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hx0.le _)) (Real.rpow_nonneg this _)
      · exact le_rfl
    linarith

/-! ### Summing the error weight -/

/-- The near region `|n - x| ≤ 1` has at most three integers. -/
theorem pd_near_sum_le (x c : ℝ) (hx : 2 ≤ x) (hc : 0 ≤ c) :
    Summable (fun n : ℕ => if |(n:ℝ) - x| ≤ 1 then c else 0) ∧
    ∑' n : ℕ, (if |(n:ℝ) - x| ≤ 1 then c else 0) ≤ 3 * c := by
  have hx0 : 0 ≤ x := by linarith
  set S := Finset.Icc (⌊x⌋₊ - 1) (⌊x⌋₊ + 1) with hS
  have hsupp : ∀ n ∉ S, (if |(n:ℝ) - x| ≤ 1 then c else 0) = 0 := by
    intro n hn
    rw [if_neg]
    intro h
    apply hn
    have hab := abs_le.mp h
    have hk1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
    have hk2 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    rw [hS, Finset.mem_Icc]
    constructor
    · have : (⌊x⌋₊ : ℝ) ≤ n + 1 := by linarith
      have : ⌊x⌋₊ ≤ n + 1 := by exact_mod_cast this
      omega
    · have : (n : ℝ) < ⌊x⌋₊ + 2 := by linarith
      have : n < ⌊x⌋₊ + 2 := by exact_mod_cast this
      omega
  refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
  rw [tsum_eq_sum hsupp]
  have hcard : S.card ≤ 3 := by rw [hS, Nat.card_Icc]; omega
  calc ∑ n ∈ S, (if |(n:ℝ) - x| ≤ 1 then c else 0) ≤ ∑ _n ∈ S, c :=
        Finset.sum_le_sum (fun n _ => by split_ifs <;> linarith)
    _ = S.card * c := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 3 * c := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hc

/-- The middle region sums to at most `2c(1 + log(2⌊x⌋ + 1))`. -/
theorem pd_mid_sum_le (x c : ℝ) (hx : 2 ≤ x) (hc : 0 ≤ c) :
    Summable (fun n : ℕ => if 1 < |(n:ℝ) - x| ∧ |(n:ℝ) - x| ≤ x / 2 then
        c * (if n = ⌊x⌋₊ then 0 else 1 / |(n:ℝ) - ⌊x⌋₊|) else 0) ∧
    ∑' n : ℕ, (if 1 < |(n:ℝ) - x| ∧ |(n:ℝ) - x| ≤ x / 2 then
        c * (if n = ⌊x⌋₊ then 0 else 1 / |(n:ℝ) - ⌊x⌋₊|) else 0)
      ≤ c * (2 * (1 + Real.log (2 * ⌊x⌋₊ + 1 : ℕ))) := by
  have hx0 : 0 ≤ x := by linarith
  set M := 2 * ⌊x⌋₊ + 1 with hM
  have hk1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have hk2 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hsupp : ∀ n ∉ Finset.range M, (if 1 < |(n:ℝ) - x| ∧ |(n:ℝ) - x| ≤ x / 2 then
        c * (if n = ⌊x⌋₊ then 0 else 1 / |(n:ℝ) - ⌊x⌋₊|) else 0) = 0 := by
    intro n hn
    rw [if_neg]
    rintro ⟨_, h2⟩
    apply hn
    rw [Finset.mem_range]
    have hab := abs_le.mp h2
    have : (n:ℝ) < (M:ℕ) := by rw [hM]; push_cast; linarith
    exact_mod_cast this
  have hkM : ⌊x⌋₊ < M := by omega
  refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
  rw [tsum_eq_sum hsupp]
  have hharm := pd_sum_inv_dist_le M ⌊x⌋₊ hkM
  calc ∑ n ∈ Finset.range M, (if 1 < |(n:ℝ) - x| ∧ |(n:ℝ) - x| ≤ x / 2 then
        c * (if n = ⌊x⌋₊ then 0 else 1 / |(n:ℝ) - ⌊x⌋₊|) else 0)
      ≤ ∑ n ∈ Finset.range M, c * (if n = ⌊x⌋₊ then 0 else 1 / |(n:ℝ) - ⌊x⌋₊|) := by
        apply Finset.sum_le_sum
        intro n _
        have : 0 ≤ c * (if n = ⌊x⌋₊ then 0 else 1 / |(n:ℝ) - ⌊x⌋₊|) := by
          apply mul_nonneg hc; split_ifs <;> positivity
        by_cases h : 1 < |(n:ℝ) - x| ∧ |(n:ℝ) - x| ≤ x / 2
        · rw [if_pos h]
        · rw [if_neg h]; exact this
    _ = c * ∑ n ∈ Finset.range M, (if n = ⌊x⌋₊ then 0 else 1 / |(n:ℝ) - ⌊x⌋₊|) := by
        rw [Finset.mul_sum]
    _ ≤ c * (2 * (1 + Real.log M)) := mul_le_mul_of_nonneg_left hharm hc

/-- **The summed error weight.** -/
theorem pdErr_tsum_le (δ A x T : ℝ) (hδ : 0 < δ) (hδ2 : δ ≤ 2) (hA : 0 ≤ A) (hx : 2 ≤ x)
    (hT : 0 < T) :
    Summable (pdErr δ A x T) ∧
    ∑' n, pdErr δ A x T n ≤ 3 * (2 / x * (4 * Real.log x) ^ A)
      + 8 * (4 * Real.log x) ^ A / T * (2 * (1 + Real.log (2 * ⌊x⌋₊ + 1 : ℕ)))
      + 3 / T * (4 * (2 * (A + 1)) ^ A * δ ^ (-(A + 1))) := by
  obtain ⟨hl2, hl1, hl0⟩ := pd_log_facts x hx
  have hx0 : 0 < x := by linarith
  have hc1 : 0 ≤ 2 / x * (4 * Real.log x) ^ A :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
  have hc2 : 0 ≤ 8 * (4 * Real.log x) ^ A / T :=
    div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _)) hT.le
  obtain ⟨hs1, hb1⟩ := pd_near_sum_le x _ hx hc1
  obtain ⟨hs2, hb2⟩ := pd_mid_sum_le x _ hx hc2
  have hs3 : Summable fun n => 3 / T * pdWeight δ A n :=
    (pdWeight_summable δ A hδ hδ2 hA).mul_left _
  have hb3 : ∑' n, 3 / T * pdWeight δ A n ≤ 3 / T * (4 * (2 * (A + 1)) ^ A * δ ^ (-(A + 1))) := by
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (pdWeight_tsum_le δ A hδ hδ2 hA) (by positivity)
  have hs : Summable (pdErr δ A x T) :=
    Summable.of_nonneg_of_le (pdErr_nonneg δ A x T) (pdErr_le_weight δ A x T)
      (pdWeight_summable δ A hδ hδ2 hA)
  refine ⟨hs, ?_⟩
  have hle := Summable.tsum_le_tsum (pdErr_le_regions δ A x T hδ hA hx hT) hs
    ((hs1.add hs2).add hs3)
  rw [Summable.tsum_add (hs1.add hs2) hs3, Summable.tsum_add hs1 hs2] at hle
  linarith

/-! ### Simplifying the bound -/

/-- `δ^{-(A+1)} ≤ (2 log x)^{A+1}` when `δ ≥ 1/(2 log x)`. -/
theorem pd_delta_pow_le (δ A L : ℝ) (hδ : 0 < δ) (hA : 0 ≤ A) (hL : 0 < L)
    (hδL : 1 / (2 * L) ≤ δ) : δ ^ (-(A + 1)) ≤ (2 * L) ^ (A + 1) := by
  rw [Real.rpow_neg hδ.le, ← Real.inv_rpow hδ.le]
  apply Real.rpow_le_rpow (by positivity) _ (by linarith)
  rw [inv_le_comm₀ hδ (by positivity)]
  simpa [one_div] using hδL

/-- The summed error weight in the shape of the theorem. -/
theorem pdErr_tsum_le_simple (δ A x T : ℝ) (hδ : 0 < δ) (hδ2 : δ ≤ 2) (hA : 0 ≤ A)
    (hx : 2 ≤ x) (hT : 0 < T) (hδL : 1 / (2 * Real.log x) ≤ δ) :
    Summable (pdErr δ A x T) ∧
    ∑' n, pdErr δ A x T n ≤ 6 * (4:ℝ) ^ A * Real.log x ^ A / x
      + 80 * (4:ℝ) ^ A * Real.log x ^ A * Real.log x / T
      + 24 * (4 * (A + 1)) ^ A * Real.log x ^ A * Real.log x / T := by
  obtain ⟨hl2, hl1, hl0⟩ := pd_log_facts x hx
  have hx0 : 0 < x := by linarith
  obtain ⟨hs, hb⟩ := pdErr_tsum_le δ A x T hδ hδ2 hA hx hT
  refine ⟨hs, hb.trans ?_⟩
  set L := Real.log x with hLdef
  have hP : (4 * L) ^ A = (4:ℝ) ^ A * L ^ A := Real.mul_rpow (by norm_num) hl0.le
  have hLA : 0 ≤ L ^ A := Real.rpow_nonneg hl0.le _
  have h4A : 0 ≤ (4:ℝ) ^ A := Real.rpow_nonneg (by norm_num) _
  -- the log of `2⌊x⌋ + 1`
  have hM : 1 + Real.log ((2 * ⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ 5 * L := by
    have hk : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0.le
    have hM1 : ((2 * ⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ 4 * x := by push_cast; linarith
    have hM0 : (0:ℝ) < ((2 * ⌊x⌋₊ + 1 : ℕ) : ℝ) := by positivity
    have h1 := Real.log_le_log hM0 hM1
    rw [Real.log_mul (by norm_num) hx0.ne'] at h1
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  -- the δ term
  have hD : δ ^ (-(A + 1)) ≤ (2 * L) ^ (A + 1) := pd_delta_pow_le δ A L hδ hA hl0 hδL
  have h2L : (2 * L) ^ (A + 1) = 2 * (2:ℝ) ^ A * L ^ A * L := by
    rw [Real.rpow_add_one (by positivity), Real.mul_rpow (by norm_num) hl0.le]; ring
  have hQ : (2 * (A + 1)) ^ A * (2:ℝ) ^ A = (4 * (A + 1)) ^ A := by
    rw [← Real.mul_rpow (by positivity) (by norm_num)]; ring_nf
  have hQ0 : 0 ≤ (2 * (A + 1)) ^ A := Real.rpow_nonneg (by positivity) _
  have t1 : 3 * (2 / x * (4 * L) ^ A) = 6 * (4:ℝ) ^ A * L ^ A / x := by rw [hP]; ring
  have t2 : 8 * (4 * L) ^ A / T * (2 * (1 + Real.log ((2 * ⌊x⌋₊ + 1 : ℕ) : ℝ)))
      ≤ 80 * (4:ℝ) ^ A * L ^ A * L / T := by
    rw [hP]
    have : 8 * ((4:ℝ) ^ A * L ^ A) / T * (2 * (1 + Real.log ((2 * ⌊x⌋₊ + 1 : ℕ) : ℝ)))
        ≤ 8 * ((4:ℝ) ^ A * L ^ A) / T * (2 * (5 * L)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc _ ≤ 8 * ((4:ℝ) ^ A * L ^ A) / T * (2 * (5 * L)) := this
      _ = 80 * (4:ℝ) ^ A * L ^ A * L / T := by ring
  have t3 : 3 / T * (4 * (2 * (A + 1)) ^ A * δ ^ (-(A + 1)))
      ≤ 24 * (4 * (A + 1)) ^ A * L ^ A * L / T := by
    calc 3 / T * (4 * (2 * (A + 1)) ^ A * δ ^ (-(A + 1)))
        ≤ 3 / T * (4 * (2 * (A + 1)) ^ A * (2 * (2:ℝ) ^ A * L ^ A * L)) := by
          rw [← h2L]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hD (by positivity)
      _ = 24 * ((2 * (A + 1)) ^ A * (2:ℝ) ^ A) * L ^ A * L / T := by ring
      _ = _ := by rw [hQ]
  -- casts in the statement of `pdErr_tsum_le`
  linarith

/-! ### The headline -/

/-- The finite sum as a `tsum` of the indicator-weighted terms. -/
theorem pd_sum_eq_tsum (f : ℕ → ℂ) (x : ℝ) :
    Summable (fun n : ℕ => if n = 0 then 0 else (if n ≤ ⌊x⌋₊ then f n else 0)) ∧
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n
      = ∑' n : ℕ, (if n = 0 then 0 else (if n ≤ ⌊x⌋₊ then f n else 0)) := by
  have hsupp : ∀ n ∉ Finset.Icc 1 ⌊x⌋₊,
      (if n = 0 then 0 else (if n ≤ ⌊x⌋₊ then f n else 0)) = 0 := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    by_cases h0 : n = 0
    · rw [if_pos h0]
    · rw [if_neg h0, if_neg]; omega
  refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
  rw [tsum_eq_sum hsupp]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Finset.mem_Icc] at hn
  rw [if_neg (by omega), if_pos hn.2]

/-- The Perron part is summable. -/
theorem pd_perron_summable (f : ℕ → ℂ) (x α T : ℝ) (hx0 : 0 < x) (hα0 : 0 < α) (hT0 : 0 < T)
    (hS : Summable fun n : ℕ => if n = 0 then 0 else ‖f n‖ * Real.exp (-α * Real.log n)) :
    Summable fun n : ℕ => (if n = 0 then 0 else f n * perronMean ((n:ℝ) / x) α T) := by
  refine Summable.of_norm_bounded
    ((hS.mul_left (T * Real.exp (α * Real.log x) / (Real.pi * α)))) ?_
  intro n
  by_cases hn : n = 0
  · simp [hn]
  · rw [if_neg hn, if_neg hn, norm_mul]
    have hn0 : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hm := perronMean_norm_le ((n:ℝ) / x) α T hα0 hT0
    have hexp : Real.exp (-α * Real.log ((n:ℝ) / x))
        = Real.exp (α * Real.log x) * Real.exp (-α * Real.log n) := by
      rw [Real.log_div hn0.ne' hx0.ne', ← Real.exp_add]; ring_nf
    rw [hexp] at hm
    calc ‖f n‖ * ‖perronMean ((n:ℝ) / x) α T‖
        ≤ ‖f n‖ * (T * (Real.exp (α * Real.log x) * Real.exp (-α * Real.log n)) /
            (Real.pi * α)) := mul_le_mul_of_nonneg_left hm (norm_nonneg _)
      _ = _ := by ring

/-- The pointwise bound in the indexed form used by the `tsum`. -/
theorem pd_diff_le_all (C θ A α δ x T : ℝ) (hC : 0 ≤ C) (hδ : δ ≤ α - θ - 1) (hδ0 : 0 < δ)
    (hx : 2 ≤ x) (hT : 1 ≤ T) (hα : 0 < α) (f : ℕ → ℂ)
    (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ C * (n:ℝ) ^ θ * (1 + Real.log n) ^ A) (n : ℕ) :
    ‖(if n = 0 then 0 else (if n ≤ ⌊x⌋₊ then f n else 0))
        - (if n = 0 then 0 else f n * perronMean ((n:ℝ) / x) α T)‖
      ≤ 2 * C * x ^ α * pdErr δ A x T n
        + (if n = ⌊x⌋₊ then C * x ^ (α - 1) * (1 + Real.log x) ^ A else 0) := by
  have hx0 : 0 < x := by linarith
  by_cases hn : n = 0
  · rw [if_pos hn, if_pos hn, sub_zero, norm_zero]
    have h1 : 0 ≤ 2 * C * x ^ α * pdErr δ A x T n :=
      mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hx0.le _))
        (pdErr_nonneg _ _ _ _ _)
    have hB00 : 0 ≤ C * x ^ (α - 1) * (1 + Real.log x) ^ A := by
      have : 0 ≤ 1 + Real.log x := by
        have := Real.log_nonneg (by linarith : (1:ℝ) ≤ x); linarith
      exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hx0.le _)) (Real.rpow_nonneg this _)
    have h2 : 0 ≤ (if n = ⌊x⌋₊ then C * x ^ (α - 1) * (1 + Real.log x) ^ A else 0) := by
      split_ifs
      · exact hB00
      · exact le_rfl
    linarith
  · rw [if_neg hn, if_neg hn]
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    exact pd_diff_le C θ A α δ x T hC hδ hδ0 hx hT hα f n hn1 (hf n hn1)

/-- The difference of the two `tsum`s, bounded by the summed pointwise bound. -/
theorem pd_tsum_diff_le (C θ A α δ x T : ℝ) (hC : 0 ≤ C) (hδ : δ ≤ α - θ - 1) (hδ0 : 0 < δ)
    (hx : 2 ≤ x) (hT : 1 ≤ T) (hα : 0 < α) (f : ℕ → ℂ)
    (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ C * (n:ℝ) ^ θ * (1 + Real.log n) ^ A)
    (hsErr : Summable (pdErr δ A x T)) :
    ‖∑' n : ℕ, ((if n = 0 then 0 else (if n ≤ ⌊x⌋₊ then f n else 0))
        - (if n = 0 then 0 else f n * perronMean ((n:ℝ) / x) α T))‖
      ≤ 2 * C * x ^ α * ∑' n, pdErr δ A x T n + C * x ^ (α - 1) * (1 + Real.log x) ^ A := by
  have hsum : HasSum (fun n : ℕ => 2 * C * x ^ α * pdErr δ A x T n
      + (if n = ⌊x⌋₊ then C * x ^ (α - 1) * (1 + Real.log x) ^ A else 0))
      (2 * C * x ^ α * ∑' n, pdErr δ A x T n + C * x ^ (α - 1) * (1 + Real.log x) ^ A) :=
    HasSum.add (hsErr.hasSum.mul_left (2 * C * x ^ α))
      (hasSum_ite_eq ⌊x⌋₊ (C * x ^ (α - 1) * (1 + Real.log x) ^ A))
  exact tsum_of_norm_bounded hsum (pd_diff_le_all C θ A α δ x T hC hδ hδ0 hx hT hα f hf)

/-- The final arithmetic, with the transcendental quantities as atoms. -/
theorem pd_final_arith (C P Q R L xa x T S B0 : ℝ) (hC : 0 ≤ C) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hR : 0 ≤ R) (hL : 0 < L) (hLA : 0 ≤ LA) (hxa : 0 ≤ xa) (hx : 0 < x) (hT : 0 < T)
    (hS : S ≤ 6 * P * LA / x + 80 * P * LA * L / T + 24 * Q * LA * L / T)
    (hB : B0 ≤ C * (xa / x) * (R * LA)) :
    2 * C * xa * S + B0 ≤ C * (172 * P + 48 * Q + R) * (xa * (LA * L) / T + xa / x * LA) := by
  have hC2 : 0 ≤ 2 * C * xa := by positivity
  have h1 := mul_le_mul_of_nonneg_left hS hC2
  have hX : 0 ≤ xa * (LA * L) / T := by positivity
  have hY : 0 ≤ xa / x * LA := by positivity
  have hform : 2 * C * xa * (6 * P * LA / x + 80 * P * LA * L / T + 24 * Q * LA * L / T)
        + C * (xa / x) * (R * LA)
      = C * (160 * P + 48 * Q) * (xa * (LA * L) / T) + C * (12 * P + R) * (xa / x * LA) := by
    ring
  have hK1 : C * (160 * P + 48 * Q) * (xa * (LA * L) / T)
      ≤ C * (172 * P + 48 * Q + R) * (xa * (LA * L) / T) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC) hX
  have hK2 : C * (12 * P + R) * (xa / x * LA)
      ≤ C * (172 * P + 48 * Q + R) * (xa / x * LA) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC) hY
  have hgoal : C * (172 * P + 48 * Q + R) * (xa * (LA * L) / T + xa / x * LA)
      = C * (172 * P + 48 * Q + R) * (xa * (LA * L) / T)
        + C * (172 * P + 48 * Q + R) * (xa / x * LA) := by ring
  rw [hgoal]
  linarith

/-- **Perron's formula for Dirichlet series** (GSM 203, Theorem 7.2, book p. 71). Let
`f : ℕ → ℂ` satisfy `|f(n)| ≤ C n^θ (1 + log n)^A` for `n ≥ 1`, with `θ ≥ -1`. For
`x, T ≥ 2` and `α ≥ θ + 1 + 1/log x`,
`Σ_{n ≤ x} f(n) = (1/2π) ∫_{-T}^{T} F(α + it) x^{α+it}/(α+it) dt + O(x^α (log x)^{A+1}/T + x^{α-1}(log x)^A)`,
where `F` is mathlib's `LSeries f`. The constant `K = C(172·4^A + 48(4(A+1))^A + 3^A)`
depends only on `A` and `C` (not on `θ`, `f`, `x`, `T` or `α`), and is chosen before them.
The sum includes `n = x`, and the integral is the book's `(1/2πi)∫_{α-iT}^{α+iT}` written
in `dt`.

Unconditional: an inequality about a general Dirichlet series, proved from the truncated
Perron lemma `perron_lemma` (Brief 61). It says nothing about primes by itself. -/
theorem perronDirichlet (A C θ : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hθ : -1 ≤ θ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f : ℕ → ℂ,
      (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ C * (n:ℝ) ^ θ * (1 + Real.log n) ^ A) →
      ∀ x T α : ℝ, 2 ≤ x → 2 ≤ T → θ + 1 + 1 / Real.log x ≤ α →
        ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n)
          - (∫ t in (-T)..T, LSeries f (α + t * I) * (x:ℂ) ^ ((α:ℂ) + t * I) / ((α:ℂ) + t * I))
              / (2 * Real.pi)‖
        ≤ K * (x ^ α * Real.log x ^ (A + 1) / T + x ^ (α - 1) * Real.log x ^ A) := by
  have hP0 : 0 ≤ (4:ℝ) ^ A := Real.rpow_nonneg (by norm_num) _
  have hQ0 : 0 ≤ (4 * (A + 1)) ^ A := Real.rpow_nonneg (by positivity) _
  have hR0 : 0 ≤ (3:ℝ) ^ A := Real.rpow_nonneg (by norm_num) _
  refine ⟨C * (172 * (4:ℝ) ^ A + 48 * (4 * (A + 1)) ^ A + (3:ℝ) ^ A), by positivity, ?_⟩
  intro f hf x T α hx hT hα
  obtain ⟨hl2, hl1, hl0⟩ := pd_log_facts x hx
  have hx0 : 0 < x := by linarith
  have hT0 : 0 < T := by linarith
  have hinvL : 0 < 1 / Real.log x := by positivity
  have hα0 : 0 < α := by linarith
  -- the exponent gap
  obtain ⟨δ, hδ0, hδ1, hδα, hδL⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ α - θ - 1 ∧
      1 / (2 * Real.log x) ≤ δ := by
    refine ⟨min (α - θ - 1) 1, lt_min (by linarith) one_pos, min_le_right _ _,
      min_le_left _ _, ?_⟩
    have h12 : 1 / (2 * Real.log x) ≤ 1 / Real.log x := by
      apply div_le_div_of_nonneg_left zero_le_one hl0; linarith
    have h1 : 1 / (2 * Real.log x) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    exact le_min (by linarith) h1
  -- summability of the coefficients on the line
  have hS : Summable fun n : ℕ => if n = 0 then 0 else ‖f n‖ * Real.exp (-α * Real.log n) := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
      ((pdWeight_summable δ A hδ0 (by linarith) hA).mul_left C)
    · split_ifs
      · exact le_rfl
      · positivity
    · by_cases hn : n = 0
      · rw [if_pos hn]; exact mul_nonneg hC (pdWeight_nonneg δ A n)
      · rw [if_neg hn]
        exact pd_coef_le C θ A α δ hC hδα f n (Nat.one_le_iff_ne_zero.mpr hn)
          (hf n (Nat.one_le_iff_ne_zero.mpr hn))
  obtain ⟨hsE, hE⟩ := pd_sum_eq_tsum f x
  have hsP := pd_perron_summable f x α T hx0 hα0 hT0 hS
  obtain ⟨hsErr, hErr⟩ := pdErr_tsum_le_simple δ A x T hδ0 (by linarith) hA hx hT0 hδL
  rw [pd_mean_eq_tsum f x α T hx0 hα0 hT0 hS, hE, ← Summable.tsum_sub hsE hsP]
  refine (pd_tsum_diff_le C θ A α δ x T hC hδα hδ0 hx (by linarith) hα0 f hf hsErr).trans ?_
  have hxa1 : x ^ (α - 1) = x ^ α / x := Real.rpow_sub_one hx0.ne' α
  have hLA1 : Real.log x ^ (A + 1) = Real.log x ^ A * Real.log x :=
    Real.rpow_add_one hl0.ne' A
  have h1L : (1 + Real.log x) ^ A ≤ (3:ℝ) ^ A * Real.log x ^ A := by
    rw [← Real.mul_rpow (by norm_num) hl0.le]
    exact Real.rpow_le_rpow (by linarith) (by linarith) hA
  have hB : C * x ^ (α - 1) * (1 + Real.log x) ^ A
      ≤ C * (x ^ α / x) * ((3:ℝ) ^ A * Real.log x ^ A) := by
    rw [hxa1]
    exact mul_le_mul_of_nonneg_left h1L (mul_nonneg hC (by positivity))
  rw [hLA1]
  have hfin := pd_final_arith C _ _ _ (Real.log x) (x ^ α) x T _ _ hC hP0 hQ0 hR0 hl0
    (Real.rpow_nonneg hl0.le _) (Real.rpow_nonneg hx0.le _) hx0 hT0 hErr hB
  rw [hxa1] at hfin ⊢
  exact hfin

end PsiQ2
