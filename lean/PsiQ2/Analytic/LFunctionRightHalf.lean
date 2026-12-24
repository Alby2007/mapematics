import PsiQ2.Analytic.LFunctionBounds
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# `L(s, χ)` on the half-plane `Re s > 1` (Brief 85)

Stage B of `docs/siegel_walfisz_plan.md`, item B2, and the log-derivative facts on `Re s > 1`
that Lemma 12.2 and Theorem 12.3 of GSM 203 use. Every statement concerns `σ = Re s > 1`, where
mathlib's `LFunction` agrees with the absolutely convergent Dirichlet series.

* `zetaSumReal σ = Σ_{n ⩾ 1} n^{-σ}`, with `zetaSumReal_le : zetaSumReal σ ⩽ σ/(σ − 1)` and
  `zetaSumReal_eq : (zetaSumReal σ : ℂ) = ζ(σ)`.
* `LFunction_norm_le_right` (the trivial upper bound): `‖L(s, χ)‖ ⩽ zetaSumReal σ ⩽ σ/(σ−1)`.
* `LFunction_norm_ge_right` (**B2**, the lower bound): `‖L(s, χ)‖ ⩾ (σ − 1)/σ`, from
  `L(s, χ)·Σ μ(n)χ(n)n^{-s} = 1`.
* `logDeriv_LFunction_norm_le`: `‖L′/L(s, χ)‖ ⩽ Σ Λ(n) n^{-σ}`, and `vmSum_eq`:
  `Σ Λ(n) n^{-σ} = −ζ′(σ)/ζ(σ)`.
* `vmSum_le_pole`: `Σ Λ(n) n^{-σ} ⩽ 1/(σ − 1) + K` for `1 < σ ⩽ 2`, with `K` absolute, through
  the entire function `(s − 1)ζ(s)` (mathlib's `LFunctionTrivChar₁ 1`), which does not vanish on
  `[1, 2]`.

All of it holds for every modulus and every character, principal included. Unconditional; nothing
about the distribution of primes follows from it by itself.
-/

namespace PsiQ2

open Complex Filter Topology
open scoped LSeries.notation

/-! ### `Σ n^{-σ}` -/

/-- `zetaSumReal σ = Σ_{n ⩾ 1} n^{-σ}`, written with the index shifted by one. -/
noncomputable def zetaSumReal (σ : ℝ) : ℝ := ∑' m : ℕ, ((m : ℝ) + 1) ^ (-σ)

theorem lr_exp_eq (σ : ℝ) : -(σ - 1) - 1 = -σ := by ring

theorem zetaSumReal_summable {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun m : ℕ => ((m : ℝ) + 1) ^ (-σ)) := by
  have h := lb_summable_rpow (σ - 1) (by linarith)
  rwa [lr_exp_eq] at h

/-- `Σ_{n ⩾ 1} n^{-σ} ⩽ σ/(σ − 1)` for `σ > 1`. -/
theorem zetaSumReal_le {σ : ℝ} (hσ : 1 < σ) : zetaSumReal σ ≤ σ / (σ - 1) := by
  have h := lb_tsum_rpow_le (σ - 1) (by linarith)
  rw [lr_exp_eq] at h
  have e : 1 + 1 / (σ - 1) = σ / (σ - 1) := by
    field_simp [show σ - 1 ≠ 0 by linarith]; ring
  rw [e] at h
  exact h

theorem zetaSumReal_pos {σ : ℝ} (hσ : 1 < σ) : 0 < zetaSumReal σ := by
  have h := (zetaSumReal_summable hσ)
  have h0 : (0 : ℝ) < ((0 : ℕ) + 1 : ℝ) ^ (-σ) := by positivity
  refine lt_of_lt_of_le h0 ?_
  have := h.le_tsum 0 (fun m _ => by positivity)
  simpa [zetaSumReal] using this

/-- `(zetaSumReal σ : ℂ) = ζ(σ)` for `σ > 1`. -/
theorem zetaSumReal_eq {σ : ℝ} (hσ : 1 < σ) : (zetaSumReal σ : ℂ) = riemannZeta σ := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hσ), zetaSumReal, ofReal_tsum]
  refine tsum_congr (fun m => ?_)
  have hpos : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  rw [ofReal_cpow hpos, one_div, ← cpow_neg]
  push_cast
  ring_nf

/-! ### Norms of `L`-series with bounded coefficients -/

theorem lr_term_succ_norm_le (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (s : ℂ) (m : ℕ) :
    ‖LSeries.term f s (m + 1)‖ ≤ ((m : ℝ) + 1) ^ (-s.re) := by
  rw [LSeries.norm_term_eq]
  simp only [Nat.add_one_ne_zero, ↓reduceIte]
  have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ s.re := by positivity
  rw [div_le_iff₀ hpos]
  push_cast
  rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
  exact hf (m + 1)

/-- `‖Σ f(n) n^{-s}‖ ⩽ Σ n^{-σ}` when `‖f(n)‖ ⩽ 1` and `σ > 1`. -/
theorem LSeries_norm_le_zetaSumReal (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) {s : ℂ}
    (hs : 1 < s.re) : ‖LSeries f s‖ ≤ zetaSumReal s.re := by
  have hsum' : Summable (fun m : ℕ => LSeries.term f s (m + 1)) :=
    Summable.of_norm_bounded (zetaSumReal_summable hs) (lr_term_succ_norm_le f hf s)
  have hsum : Summable (LSeries.term f s) := (summable_nat_add_iff 1).mp hsum'
  have hL : HasSum (LSeries.term f s) (LSeries f s) := hsum.hasSum
  have hshift := (hasSum_nat_add_iff' 1).mpr hL
  simp only [Finset.range_one, Finset.sum_singleton, LSeries.term_zero, sub_zero] at hshift
  exact hshift.norm_le_of_bounded (zetaSumReal_summable hs).hasSum
    (lr_term_succ_norm_le f hf s)

/-! ### The trivial upper bound and the lower bound (B2) -/

/-- **The trivial upper bound.** For every `χ` mod `q ⩾ 1` and `Re s = σ > 1`:
`‖L(s, χ)‖ ⩽ Σ n^{-σ} ⩽ σ/(σ − 1)`. -/
theorem LFunction_norm_le_right {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 1 < s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ zetaSumReal s.re ∧ zetaSumReal s.re ≤ s.re / (s.re - 1) := by
  refine ⟨?_, zetaSumReal_le hs⟩
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  exact LSeries_norm_le_zetaSumReal _ (fun n => DirichletCharacter.norm_le_one χ _) hs

open scoped ArithmeticFunction.Moebius in
/-- **B2, the lower bound.** For every `χ` mod `q ⩾ 1` (principal included) and `Re s = σ > 1`:
`‖L(s, χ)‖ ⩾ (σ − 1)/σ`. Proof: `L(s, χ)·Σ μ(n)χ(n) n^{-s} = 1` and the second factor has norm at
most `Σ n^{-σ} ⩽ σ/(σ − 1)`. -/
theorem LFunction_norm_ge_right {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 1 < s.re) : (s.re - 1) / s.re ≤ ‖DirichletCharacter.LFunction χ s‖ := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  have hmul := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  have hbd : ‖LSeries (↗χ * ↗μ) s‖ ≤ zetaSumReal s.re := by
    refine LSeries_norm_le_zetaSumReal _ (fun n => ?_) hs
    simp only [Pi.mul_apply, norm_mul]
    have h1 := DirichletCharacter.norm_le_one χ (n : ZMod q)
    have h2 : ‖((μ n : ℤ) : ℂ)‖ ≤ 1 := by
      rw [norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    calc ‖χ (n : ZMod q)‖ * ‖((μ n : ℤ) : ℂ)‖ ≤ 1 * 1 :=
          mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hZ := zetaSumReal_le hs
  have hZ0 := zetaSumReal_pos hs
  have hσ0 : 0 < s.re := by linarith
  have hn : ‖LSeries (fun n => χ n) s‖ * ‖LSeries (↗χ * ↗μ) s‖ = 1 := by
    rw [← norm_mul, hmul, norm_one]
  have hpos : 0 < ‖LSeries (↗χ * ↗μ) s‖ := by
    rcases (norm_nonneg (LSeries (↗χ * ↗μ) s)).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hn; exact absurd hn zero_ne_one
  have hge : 1 / zetaSumReal s.re ≤ ‖LSeries (fun n => χ n) s‖ := by
    rw [div_le_iff₀ hZ0]
    calc 1 = ‖LSeries (fun n => χ n) s‖ * ‖LSeries (↗χ * ↗μ) s‖ := hn.symm
      _ ≤ ‖LSeries (fun n => χ n) s‖ * zetaSumReal s.re :=
          mul_le_mul_of_nonneg_left hbd (norm_nonneg _)
  refine le_trans ?_ hge
  rw [div_le_div_iff₀ hσ0 hZ0]
  have : zetaSumReal s.re * (s.re - 1) ≤ s.re := by
    rw [le_div_iff₀ (by linarith)] at hZ; linarith
  linarith

/-! ### The log-derivative on `Re s > 1` -/

/-- `vmSum σ = Σ_{n ⩾ 1} Λ(n) n^{-σ}`. -/
noncomputable def vmSum (σ : ℝ) : ℝ :=
  ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ)

theorem lr_vm_term_eq (σ : ℝ) (n : ℕ) :
    LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n
      = ((ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn.ne']
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [Real.rpow_neg hn0, ofReal_mul, ofReal_inv, ofReal_cpow hn0, div_eq_mul_inv]
    push_cast
    rfl

theorem vmSum_hasSum {σ : ℝ} (hσ : 1 < σ) :
    HasSum (fun n : ℕ => ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ)) (vmSum σ) := by
  have hL := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ : ℂ)) (by simpa using hσ)
  have hc : Summable (fun n : ℕ =>
      ((ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) : ℝ) : ℂ)) := by
    refine hL.congr (fun n => ?_)
    exact lr_vm_term_eq σ n
  exact (Complex.summable_ofReal.mp hc).hasSum

/-- `Σ Λ(n) n^{-σ} = −ζ′(σ)/ζ(σ)` for `σ > 1`. -/
theorem vmSum_eq {σ : ℝ} (hσ : 1 < σ) :
    (vmSum σ : ℂ) = -deriv riemannZeta σ / riemannZeta σ := by
  have hσc : 1 < (σ : ℂ).re := by simpa using hσ
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hσc, LSeries, vmSum,
    ofReal_tsum]
  exact tsum_congr (fun n => (lr_vm_term_eq σ n).symm)

/-- `deriv L(·, χ) = deriv (Σ χ(n) n^{-s})` at `Re s > 1`. -/
theorem lr_deriv_LFunction_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 1 < s.re) :
    deriv (DirichletCharacter.LFunction χ) s = deriv (LSeries (fun n => χ n)) s := by
  apply Filter.EventuallyEq.deriv_eq
  have ho : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const continuous_re
  filter_upwards [ho.mem_nhds hs] with w hw
  exact DirichletCharacter.LFunction_eq_LSeries χ hw

/-- **The log-derivative domination.** For every `χ` mod `q ⩾ 1` and `Re s = σ > 1`:
`‖L′(s, χ)/L(s, χ)‖ ⩽ Σ Λ(n) n^{-σ}` (`= −ζ′(σ)/ζ(σ)` by `vmSum_eq`). -/
theorem logDeriv_LFunction_norm_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 1 < s.re) :
    ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖
      ≤ vmSum s.re := by
  rw [lr_deriv_LFunction_eq χ hs, DirichletCharacter.LFunction_eq_LSeries χ hs]
  have htw := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
  have e : deriv (LSeries (fun n => χ n)) s / LSeries (fun n => χ n) s
      = -LSeries (↗χ * ↗ArithmeticFunction.vonMangoldt) s := by
    rw [htw, neg_div, neg_neg]
  rw [e, norm_neg]
  have hσ : 1 < s.re := hs
  have hL := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := s) hs
  have hsum : Summable (LSeries.term (↗χ * ↗ArithmeticFunction.vonMangoldt) s) := by
    refine Summable.of_norm_bounded (vmSum_hasSum hσ).summable (fun n => ?_)
    rw [LSeries.norm_term_eq]
    split_ifs with hn
    · subst hn; simp
    · simp only [Pi.mul_apply, norm_mul]
      have h1 := DirichletCharacter.norm_le_one χ (n : ZMod q)
      have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
      have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      rw [Real.rpow_neg hnpos.le, ← div_eq_mul_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hΛ]
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc ‖χ (n : ZMod q)‖ * ArithmeticFunction.vonMangoldt n
          ≤ 1 * ArithmeticFunction.vonMangoldt n := mul_le_mul_of_nonneg_right h1 hΛ
        _ = _ := one_mul _
  refine hsum.hasSum.norm_le_of_bounded (vmSum_hasSum hσ) (fun n => ?_)
  rw [LSeries.norm_term_eq]
  split_ifs with hn
  · subst hn; simp
  · simp only [Pi.mul_apply, norm_mul]
    have h1 := DirichletCharacter.norm_le_one χ (n : ZMod q)
    have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [Real.rpow_neg hnpos.le, ← div_eq_mul_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hΛ]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc ‖χ (n : ZMod q)‖ * ArithmeticFunction.vonMangoldt n
        ≤ 1 * ArithmeticFunction.vonMangoldt n := mul_le_mul_of_nonneg_right h1 hΛ
      _ = _ := one_mul _

/-! ### The pole term: `−ζ′/ζ(σ) ⩽ 1/(σ − 1) + K` on `(1, 2]` -/

/-- The entire function `h(s) = (s − 1)ζ(s)` (mathlib's `LFunctionTrivChar₁ 1`). -/
noncomputable abbrev zetaOne : ℂ → ℂ := DirichletCharacter.LFunctionTrivChar₁ 1

theorem zetaOne_ne_zero {t : ℝ} (ht : 1 ≤ t) : zetaOne t ≠ 0 := by
  rcases ht.lt_or_eq with h | h
  · have h1 : (t : ℂ) ≠ 1 := by
      intro e; have := congrArg Complex.re e; simp at this; linarith
    rw [zetaOne, lb_trivChar₁_one_eq h1]
    refine mul_ne_zero (sub_ne_zero.mpr h1) (riemannZeta_ne_zero_of_one_le_re ?_)
    simp; linarith
  · rw [← h]
    push_cast
    exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 1

/-- For `σ > 1`: `−ζ′(σ)/ζ(σ) = 1/(σ − 1) − h′(σ)/h(σ)`. -/
theorem lr_neg_logDeriv_zeta_eq {σ : ℝ} (hσ : 1 < σ) :
    -deriv riemannZeta σ / riemannZeta σ
      = 1 / ((σ : ℂ) - 1) - deriv zetaOne σ / zetaOne σ := by
  have hs1 : (σ : ℂ) ≠ 1 := by
    intro e; have := congrArg Complex.re e; simp at this; linarith
  have hsub : (σ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hh : zetaOne σ ≠ 0 := zetaOne_ne_zero hσ.le
  have hev : riemannZeta =ᶠ[𝓝 (σ : ℂ)] fun w => zetaOne w / (w - 1) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hs1] with w hw
    have hw1 : w ≠ 1 := hw
    rw [zetaOne, lb_trivChar₁_one_eq hw1]
    field_simp [sub_ne_zero.mpr hw1]
  have hd : HasDerivAt (fun w => zetaOne w / (w - 1))
      ((deriv zetaOne σ * ((σ : ℂ) - 1) - zetaOne σ * 1) / ((σ : ℂ) - 1) ^ 2) σ := by
    have h1 := ((DirichletCharacter.differentiable_LFunctionTrivChar₁ 1) σ).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => w - 1) 1 σ := (hasDerivAt_id _).sub_const 1
    exact h1.div h2 hsub
  rw [hev.deriv_eq, hd.deriv, hev.eq_of_nhds]
  field_simp
  ring

theorem lr_logDeriv_zetaOne_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc (1 : ℝ) 2, ‖deriv zetaOne t / zetaOne t‖ ≤ C := by
  have hdiff := DirichletCharacter.differentiable_LFunctionTrivChar₁ 1
  have hcd : Continuous (deriv zetaOne) :=
    (hdiff.contDiff (n := 1)).continuous_deriv le_rfl
  have hc : ContinuousOn (fun t : ℝ => deriv zetaOne t / zetaOne t) (Set.Icc 1 2) := by
    refine ContinuousOn.div (hcd.comp continuous_ofReal).continuousOn
      (hdiff.continuous.comp continuous_ofReal).continuousOn ?_
    intro t ht
    exact zetaOne_ne_zero ht.1
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact ⟨max C 0, le_max_right _ _, fun t ht => (hC t ht).trans (le_max_left _ _)⟩

/-- **The pole term.** There is an absolute `K` with `Σ Λ(n) n^{-σ} ⩽ 1/(σ − 1) + K` for
`1 < σ ⩽ 2`; by `vmSum_eq` the left side is `−ζ′(σ)/ζ(σ)`. -/
theorem vmSum_le_pole :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ σ : ℝ, 1 < σ → σ ≤ 2 → vmSum σ ≤ 1 / (σ - 1) + K := by
  obtain ⟨C, hC0, hC⟩ := lr_logDeriv_zetaOne_bounded
  refine ⟨C, hC0, fun σ hσ hσ2 => ?_⟩
  have e := vmSum_eq hσ
  rw [lr_neg_logDeriv_zeta_eq hσ] at e
  have hre := congrArg Complex.re e
  have h1 : (1 / ((σ : ℂ) - 1)).re = 1 / (σ - 1) := by
    have : (1 / ((σ : ℂ) - 1)) = ((1 / (σ - 1) : ℝ) : ℂ) := by push_cast; ring
    rw [this, ofReal_re]
  rw [ofReal_re, sub_re, h1] at hre
  have hb := hC σ ⟨hσ.le, hσ2⟩
  have hneg : -(deriv zetaOne σ / zetaOne σ).re ≤ ‖deriv zetaOne σ / zetaOne σ‖ := by
    have := Complex.abs_re_le_norm (deriv zetaOne σ / zetaOne σ)
    linarith [neg_le_abs (deriv zetaOne σ / zetaOne σ).re]
  linarith

/-- The pole term in the `ζ` form: `Re(−ζ′(σ)/ζ(σ)) ⩽ 1/(σ − 1) + K` for `1 < σ ⩽ 2`. -/
theorem neg_logDeriv_riemannZeta_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      (-deriv riemannZeta σ / riemannZeta σ).re ≤ 1 / (σ - 1) + K := by
  obtain ⟨K, hK, h⟩ := vmSum_le_pole
  refine ⟨K, hK, fun σ hσ hσ2 => ?_⟩
  rw [← vmSum_eq hσ, ofReal_re]
  exact h σ hσ hσ2

end PsiQ2
