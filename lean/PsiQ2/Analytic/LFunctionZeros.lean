import PsiQ2.Analytic.LandauLemma
import PsiQ2.Analytic.LFunctionRightHalf

/-!
# Zeros of `L(s, χ)` near `Re s = 1` (Brief 86, WS2–WS3)

Landau's lemma (`PsiQ2.landau_lemma`, `PsiQ2.landau_zero_count`) applied to Dirichlet
`L`-functions, for every character of every modulus. Imprimitive characters need no primitive
reduction: Brief 85's bounds hold for every character, and the zeros counted are those of
`L(s, χ)` itself.

* `lzeroFn χ` is `L(s, χ)` for `χ ≠ 1` and `(s − 1) L(s, χ₀)` (mathlib's `LFunctionTrivChar₁`)
  for `χ = 1`: entire, with the same zeros as `L(s, χ)` with multiplicity
  (`lzeroFn_eq_zero_iff`, `lzeroFn_analyticOrderAt_eq`) and non-zero at `s = 1`.
* `lzero_count` (B3): the zeros in `closedBall (1 + η + it) (2/5)`, with multiplicity, number at
  most `K (log(q(|t| + 2)) + log(1/η))`, for `0 < η ≤ 1/10`.
* `lzero_logDeriv` (B4): for `‖s − (1 + η + it)‖ ≤ 1/5`, `s ≠ 1`, `L(s, χ) ≠ 0`,
  `L′/L(s, χ) + 1_{χ=1}/(s − 1) − Σ m(ρ)/(s − ρ)` is at most `K (log(q(|t| + 2)) + log(1/η))`.
* `lzero_logDeriv_tenth`: the case `η = 1/10`, error `K log(q(|t| + 2))`, with
  `strip_mem_tenth_disc`: every `σ + it` with `9/10 ≤ σ ≤ 13/10` lies within `1/5` of
  `11/10 + it`.
* `lemma12_2` (B5, Koukoulopoulos Lemma 12.2 in the form proved here): for `1 < σ ≤ 6/5`,
  `−Re L′/L(σ + it, χ) ≤ Re(1_{χ=1}/(s − 1)) − Σ m′(ρ) Re 1/(s − ρ) + K log(q(|t| + 2))` for any
  `0 ≤ m′ ≤ m` on the zeros in `closedBall (11/10 + it) (2/5)`.

All unconditional. These are classical facts about `L`-functions; nothing about the
distribution of primes follows from them on their own.
-/

open Complex Metric Set Filter Topology MeromorphicOn DirichletCharacter

namespace PsiQ2

open Classical in
/-- The entire function with the zeros of `L(s, χ)`: `L(s, χ)` itself for `χ ≠ 1`, and
`(s − 1) L(s, χ₀)` (mathlib's `LFunctionTrivChar₁`) for `χ = 1`. -/
noncomputable def lzeroFn {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  if χ = 1 then LFunctionTrivChar₁ q else LFunction χ

theorem lzeroFn_one {q : ℕ} [NeZero q] :
    lzeroFn (1 : DirichletCharacter ℂ q) = LFunctionTrivChar₁ q := by simp [lzeroFn]

theorem lzeroFn_of_ne_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    lzeroFn χ = LFunction χ := by simp [lzeroFn, hχ]

theorem lzeroFn_differentiable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Differentiable ℂ (lzeroFn χ) := by
  by_cases hχ : χ = 1
  · subst hχ; rw [lzeroFn_one]; exact differentiable_LFunctionTrivChar₁ q
  · rw [lzeroFn_of_ne_one hχ]; exact differentiable_LFunction hχ

theorem lzeroFn_analyticOnNhd {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (S : Set ℂ) :
    AnalyticOnNhd ℂ (lzeroFn χ) S :=
  fun z _ => (lzeroFn_differentiable χ).analyticAt z

theorem lzeroFn_one_eq {q : ℕ} [NeZero q] {s : ℂ} (hs : s ≠ 1) :
    lzeroFn (1 : DirichletCharacter ℂ q) s =
      (s - 1) * LFunction (1 : DirichletCharacter ℂ q) s := by
  rw [lzeroFn_one, LFunctionTrivChar₁, Function.update_of_ne hs]

theorem lzeroFn_at_one_ne_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    lzeroFn χ 1 ≠ 0 := by
  by_cases hχ : χ = 1
  · subst hχ; rw [lzeroFn_one]; exact LFunctionTrivChar₁_apply_one_ne_zero q
  · rw [lzeroFn_of_ne_one hχ]; exact LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp)

/-- Away from `s = 1`, `lzeroFn χ` vanishes exactly where `L(s, χ)` does. -/
theorem lzeroFn_eq_zero_iff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : s ≠ 1) : lzeroFn χ s = 0 ↔ LFunction χ s = 0 := by
  by_cases hχ : χ = 1
  · subst hχ; rw [lzeroFn_one_eq hs, mul_eq_zero, sub_eq_zero]; simp [hs]
  · rw [lzeroFn_of_ne_one hχ]

/-- Away from `s = 1`, `lzeroFn χ` and `L(s, χ)` have the same order of vanishing. -/
theorem lzeroFn_analyticOrderAt_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : s ≠ 1) : analyticOrderAt (lzeroFn χ) s = analyticOrderAt (LFunction χ) s := by
  by_cases hχ : χ = 1
  · subst hχ
    have hev : lzeroFn (1 : DirichletCharacter ℂ q) =ᶠ[𝓝 s]
        (fun z => z - 1) * LFunction (1 : DirichletCharacter ℂ q) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hs] with z hz
      exact lzeroFn_one_eq hz
    have hLan : AnalyticAt ℂ (LFunction (1 : DirichletCharacter ℂ q)) s := by
      apply DifferentiableOn.analyticAt (s := {1}ᶜ)
      · intro z hz
        exact (differentiableAt_LFunction _ z (Or.inl hz)).differentiableWithinAt
      · exact isOpen_compl_singleton.mem_nhds hs
    rw [analyticOrderAt_congr hev, analyticOrderAt_mul (by fun_prop) hLan]
    have h0 : analyticOrderAt (fun z : ℂ => z - 1) s = 0 := by
      rw [AnalyticAt.analyticOrderAt_eq_zero (by fun_prop)]
      exact sub_ne_zero.mpr hs
    rw [h0, zero_add]
  · rw [lzeroFn_of_ne_one hχ]

/-- A non-zero value of the divisor of an analytic function is a zero of it. -/
theorem eq_zero_of_divisor_ne_zero {g : ℂ → ℂ} {U : Set ℂ} (hg : AnalyticOnNhd ℂ g U) {u : ℂ}
    (h : divisor g U u ≠ 0) : g u = 0 := by
  have hu : u ∈ U := by
    by_contra hu; exact h ((divisor g U).apply_eq_zero_of_notMem hu)
  by_contra hne
  apply h
  rw [divisor_apply hg.meromorphicOn hu, (hg u hu).meromorphicOrderAt_eq,
    (hg u hu).analyticOrderAt_eq_zero.mpr hne]
  simp

/-- Every zero of `lzeroFn χ` has real part less than `1`. -/
theorem lzeroFn_zero_re_lt_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {u : ℂ}
    (hu : lzeroFn χ u = 0) : u.re < 1 := by
  have hu1 : u ≠ 1 := fun h => lzeroFn_at_one_ne_zero χ (h ▸ hu)
  have hL : LFunction χ u = 0 := (lzeroFn_eq_zero_iff χ hu1).mp hu
  by_contra hre
  exact LFunction_ne_zero_of_one_le_re χ (Or.inr hu1) (not_lt.mp hre) hL

/-! ### Bounds for `lzeroFn` -/

theorem lzeroFn_one_at_one_norm_le {q : ℕ} [NeZero q] :
    ‖lzeroFn (1 : DirichletCharacter ℂ q) 1‖ ≤ 1 := by
  rw [lzeroFn_one, LFunctionTrivChar₁, Function.update_self]
  refine (Finset.norm_prod_le _ _).trans
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun p hp => ?_)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
  have hpc : (1 - (p : ℂ)⁻¹) = ((1 - (p : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; ring
  have hinv : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
  have hinv0 : 0 < (p : ℝ)⁻¹ := by positivity
  rw [hpc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  linarith

/-- Upper bound for `lzeroFn` on `Re s ≥ 1/5`, from Brief 85. -/
theorem lzeroFn_norm_le : ∃ K : ℝ, 1 ≤ K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (s : ℂ), 1 / 5 ≤ s.re → ‖lzeroFn χ s‖ ≤ K * q * (‖s‖ + 2) ^ 2 := by
  obtain ⟨K₁, hK₁, h₁⟩ := LFunction_norm_le_nonprincipal (1 / 5) (by norm_num)
  obtain ⟨K₂, hK₂, h₂⟩ := sub_one_mul_LFunction_one_norm_le (1 / 5) (by norm_num)
  refine ⟨K₁ + K₂ + 1, by linarith, fun q _ χ s hs => ?_⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hs2 : 1 ≤ ‖s‖ + 2 := by linarith [norm_nonneg s]
  have hsq : ‖s‖ + 2 ≤ (‖s‖ + 2) ^ 2 := by nlinarith
  have hKq : 1 ≤ (K₁ + K₂ + 1) * q := by nlinarith
  by_cases hχ : χ = 1
  · subst hχ
    by_cases hs1 : s = 1
    · subst hs1
      calc ‖lzeroFn (1 : DirichletCharacter ℂ q) 1‖ ≤ 1 := lzeroFn_one_at_one_norm_le
        _ ≤ (K₁ + K₂ + 1) * q * 1 := by linarith
        _ ≤ (K₁ + K₂ + 1) * q * (‖(1 : ℂ)‖ + 2) ^ 2 := by
          gcongr; norm_num
    · rw [lzeroFn_one_eq hs1]
      calc _ ≤ K₂ * q * (‖s‖ + 2) ^ 2 := h₂ q s hs1 hs
        _ ≤ _ := by gcongr; linarith
  · rw [lzeroFn_of_ne_one hχ]
    calc _ ≤ K₁ * q * (‖s‖ + 2) := h₁ q χ hχ s hs
      _ ≤ K₁ * q * (‖s‖ + 2) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ ≤ _ := by gcongr; linarith

/-- Lower bound for `lzeroFn` at `1 + η + it`, from Brief 85. -/
theorem lzeroFn_norm_ge {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {η t : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) : η ^ 2 / 2 ≤ ‖lzeroFn χ (1 + η + t * I)‖ := by
  set w : ℂ := 1 + η + t * I with hw
  have hre : w.re = 1 + η := by simp [w]
  have hL : η / 2 ≤ ‖LFunction χ w‖ := by
    have h := LFunction_norm_ge_right χ (s := w) (by rw [hre]; linarith)
    rw [hre, show 1 + η - 1 = η by ring] at h
    refine le_trans ?_ h
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    nlinarith
  by_cases hχ : χ = 1
  · subst hχ
    have hw1 : w ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      rw [hre] at this
      simp at this
      linarith
    rw [lzeroFn_one_eq hw1, norm_mul]
    have h1 : η ≤ ‖w - 1‖ := by
      have := Complex.abs_re_le_norm (w - 1)
      have hr : (w - 1).re = η := by simp [w]
      rw [hr, abs_of_pos hη] at this
      exact this
    calc η ^ 2 / 2 = η * (η / 2) := by ring
      _ ≤ ‖w - 1‖ * ‖LFunction 1 w‖ := mul_le_mul h1 hL (by positivity) (norm_nonneg _)
  · rw [lzeroFn_of_ne_one hχ]
    refine le_trans ?_ hL
    nlinarith

/-- The arithmetic behind `M ≪ log(q(|t| + 2)) + log(1/η)`. -/
theorem lz_log_arith {K q η t : ℝ} (hK : 1 ≤ K) (hq : 1 ≤ q) (hη : 0 < η) (hη1 : η ≤ 1) :
    Real.log (K * q * (|t| + 4) ^ 2) - Real.log (η ^ 2 / 2) ≤
      (Real.log K / Real.log 2 + 5) * (Real.log (q * (|t| + 2)) + Real.log (1 / η)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : 0 ≤ |t| := abs_nonneg t
  have hlK : 0 ≤ Real.log K := Real.log_nonneg hK
  have hlq : 0 ≤ Real.log q := Real.log_nonneg hq
  have hlη : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
  have hLq : Real.log (q * (|t| + 2)) = Real.log q + Real.log (|t| + 2) :=
    Real.log_mul (by positivity) (by positivity)
  have hLq2 : Real.log 2 ≤ Real.log (q * (|t| + 2)) :=
    Real.log_le_log (by norm_num) (by nlinarith)
  have hB : Real.log (K * q * (|t| + 4) ^ 2) =
      Real.log K + Real.log q + 2 * Real.log (|t| + 4) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    push_cast; ring
  have h4 : Real.log (|t| + 4) ≤ Real.log 2 + Real.log (|t| + 2) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) (by linarith)
  have hb : Real.log (η ^ 2 / 2) = -2 * Real.log (1 / η) - Real.log 2 := by
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow, one_div, Real.log_inv]
    push_cast; ring
  have hKL : Real.log K ≤ Real.log K / Real.log 2 * Real.log (q * (|t| + 2)) := by
    calc Real.log K = Real.log K / Real.log 2 * Real.log 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hLq2 (by positivity)
  have hKη : 0 ≤ Real.log K / Real.log 2 * Real.log (1 / η) := by positivity
  rw [hB, hb]
  nlinarith

/-- The data for Landau's lemma at the centre `1 + η + it` with `R = 1/5`: a bound
`‖lzeroFn χ‖ ≤ e^M ‖lzeroFn χ (1 + η + it)‖` on `sphere (1 + η + it) (4/5)` with
`M = K (log(q(|t| + 2)) + log(1/η))`. -/
theorem lzero_landau_bound : ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (η t : ℝ), 0 < η → η ≤ 1 / 10 →
    0 < K * (Real.log (q * (|t| + 2)) + Real.log (1 / η)) ∧
    ∀ z ∈ sphere (1 + η + t * I : ℂ) (4 * (1 / 5)), ‖lzeroFn χ z‖ ≤
      Real.exp (K * (Real.log (q * (|t| + 2)) + Real.log (1 / η))) *
        ‖lzeroFn χ (1 + η + t * I)‖ := by
  obtain ⟨K₂, hK₂, hb⟩ := lzeroFn_norm_le
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK0 : 0 < Real.log K₂ / Real.log 2 + 5 := by
    have := Real.log_nonneg hK₂; positivity
  refine ⟨Real.log K₂ / Real.log 2 + 5, hK0, fun q _ χ η t hη hη1 => ?_⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have ht : 0 ≤ |t| := abs_nonneg t
  have hlη : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
  have hLq2 : Real.log 2 ≤ Real.log (q * (|t| + 2)) :=
    Real.log_le_log (by norm_num) (by nlinarith)
  refine ⟨by nlinarith, fun z hz => ?_⟩
  set c : ℂ := 1 + η + t * I with hc
  set M := (Real.log K₂ / Real.log 2 + 5) * (Real.log (q * (|t| + 2)) + Real.log (1 / η))
  rw [mem_sphere, dist_eq_norm] at hz
  have hcre : c.re = 1 + η := by simp [c]
  have hcim : c.im = t := by simp [c]
  have hzre : 1 / 5 ≤ z.re := by
    have h1 := Complex.abs_re_le_norm (z - c)
    rw [Complex.sub_re, hcre, hz] at h1
    have := neg_abs_le (z.re - (1 + η))
    linarith
  have hcnorm : ‖c‖ ≤ 1 + η + |t| := by
    have := Complex.norm_le_abs_re_add_abs_im c
    rw [hcre, hcim, abs_of_pos (by linarith)] at this
    exact this
  have hznorm : ‖z‖ + 2 ≤ |t| + 4 := by
    have : ‖z‖ ≤ ‖c‖ + ‖z - c‖ := by
      calc ‖z‖ = ‖c + (z - c)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    linarith
  set B : ℝ := K₂ * q * (|t| + 4) ^ 2 with hB
  set b : ℝ := η ^ 2 / 2 with hbdef
  have hBpos : 0 < B := by positivity
  have hbpos : 0 < b := by positivity
  have hgz : ‖lzeroFn χ z‖ ≤ B := by
    refine (hb q χ z hzre).trans ?_
    have : 0 ≤ ‖z‖ + 2 := by positivity
    rw [hB]
    gcongr
  have hgc : b ≤ ‖lzeroFn χ c‖ := lzeroFn_norm_ge χ hη (by linarith)
  have hlog : Real.log (B / b) ≤ M := by
    rw [Real.log_div hBpos.ne' hbpos.ne']
    exact lz_log_arith hK₂ hq hη (by linarith)
  have hexp : B / b ≤ Real.exp M := by
    rw [← Real.exp_log (div_pos hBpos hbpos)]
    exact Real.exp_le_exp.mpr hlog
  calc ‖lzeroFn χ z‖ ≤ B := hgz
    _ = B / b * b := by field_simp
    _ ≤ Real.exp M * ‖lzeroFn χ c‖ := mul_le_mul hexp hgc hbpos.le (Real.exp_pos _).le

/-- **B3, zero count.** For `0 < η ≤ 1/10`, the zeros of `L(s, χ)` (as zeros of `lzeroFn χ`) in
`closedBall (1 + η + it) (2/5)`, counted with multiplicity, number at most
`K (log(q(|t| + 2)) + log(1/η))`, uniformly in `q`, `χ`, `t` and `η`. Unconditional. -/
theorem lzero_count : ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (η t : ℝ), 0 < η → η ≤ 1 / 10 →
    ((∑ᶠ ρ, divisor (lzeroFn χ) (closedBall (1 + η + t * I : ℂ) (2 / 5)) ρ : ℤ) : ℝ) ≤
      K * (Real.log (q * (|t| + 2)) + Real.log (1 / η)) := by
  obtain ⟨K, hK, hdata⟩ := lzero_landau_bound
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨K / Real.log 2, by positivity, fun q _ χ η t hη hη1 => ?_⟩
  obtain ⟨hMpos, hbd⟩ := hdata q χ η t hη hη1
  have hgc : lzeroFn χ (1 + η + t * I) ≠ 0 := by
    have := lzeroFn_norm_ge χ (t := t) hη (by linarith)
    intro h; rw [h, norm_zero] at this; nlinarith
  have h := landau_zero_count (R := 1 / 5) (by norm_num) hMpos.le
    (lzeroFn_analyticOnNhd χ _) hgc hbd
  rw [show (2 : ℝ) * (1 / 5) = 2 / 5 by norm_num] at h
  refine h.trans (le_of_eq ?_)
  field_simp

open Classical in
/-- The logarithmic derivative of `lzeroFn χ` is `L′/L + 1_{χ=1}/(s − 1)`. -/
theorem lzeroFn_logDeriv_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : s ≠ 1) (hL : LFunction χ s ≠ 0) :
    deriv (lzeroFn χ) s / lzeroFn χ s =
      deriv (LFunction χ) s / LFunction χ s + (if χ = 1 then 1 / (s - 1) else 0) := by
  by_cases hχ : χ = 1
  · subst hχ
    simp only [↓reduceIte]
    have hev : lzeroFn (1 : DirichletCharacter ℂ q) =ᶠ[𝓝 s]
        fun z => (z - 1) * LFunction (1 : DirichletCharacter ℂ q) z := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hs] with z hz
      exact lzeroFn_one_eq hz
    have hLd := (differentiableAt_LFunction (1 : DirichletCharacter ℂ q) s (Or.inl hs)).hasDerivAt
    have hd : HasDerivAt (fun z => (z - 1) * LFunction (1 : DirichletCharacter ℂ q) z)
        (1 * LFunction 1 s + (s - 1) * deriv (LFunction 1) s) s :=
      ((hasDerivAt_id' s).sub_const 1).mul hLd
    rw [hev.deriv_eq, hd.deriv, hev.eq_of_nhds]
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
    field_simp
    ring
  · simp only [hχ, ↓reduceIte, add_zero, lzeroFn_of_ne_one hχ]

open Classical in
/-- **B4.** For `0 < η ≤ 1/10`, `‖s − (1 + η + it)‖ ≤ 1/5`, `s ≠ 1` and `L(s, χ) ≠ 0`,
`‖L′/L(s, χ) + 1_{χ=1}/(s − 1) − Σᶠ ρ, m(ρ)/(s − ρ)‖ ≤ K (log(q(|t| + 2)) + log(1/η))`, the sum
over the zeros in `closedBall (1 + η + it) (2/5)` with multiplicity `m`, uniformly in `q`, `χ`,
`t`, `η` and `s`. Unconditional. -/
theorem lzero_logDeriv : ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (η t : ℝ), 0 < η → η ≤ 1 / 10 → ∀ s : ℂ, ‖s - (1 + η + t * I)‖ ≤ 1 / 5 → s ≠ 1 →
    LFunction χ s ≠ 0 →
    ‖deriv (LFunction χ) s / LFunction χ s + (if χ = 1 then 1 / (s - 1) else 0) -
      ∑ᶠ ρ, (divisor (lzeroFn χ) (closedBall (1 + η + t * I : ℂ) (2 / 5)) ρ : ℂ) / (s - ρ)‖ ≤
      K * (Real.log (q * (|t| + 2)) + Real.log (1 / η)) := by
  obtain ⟨K, hK, hdata⟩ := lzero_landau_bound
  refine ⟨60 * K, by positivity, fun q _ χ η t hη hη1 s hs hs1 hL => ?_⟩
  obtain ⟨hMpos, hbd⟩ := hdata q χ η t hη hη1
  have hgc : lzeroFn χ (1 + η + t * I) ≠ 0 := by
    have := lzeroFn_norm_ge χ (t := t) hη (by linarith)
    intro h; rw [h, norm_zero] at this; nlinarith
  have hgz : lzeroFn χ s ≠ 0 := fun h => hL ((lzeroFn_eq_zero_iff χ hs1).mp h)
  have h := landau_lemma (R := 1 / 5) (by norm_num) hMpos (lzeroFn_analyticOnNhd χ _) hgc hbd
    hs hgz
  rw [show (2 : ℝ) * (1 / 5) = 2 / 5 by norm_num, lzeroFn_logDeriv_eq χ hs1 hL] at h
  refine h.trans (le_of_eq ?_)
  ring

/-- Every `σ + it` with `9/10 ≤ σ ≤ 13/10` lies within `1/5` of `11/10 + it`. -/
theorem strip_mem_tenth_disc {σ t : ℝ} (h1 : 9 / 10 ≤ σ) (h2 : σ ≤ 13 / 10) :
    ‖((σ : ℂ) + t * I) - (11 / 10 + t * I)‖ ≤ 1 / 5 := by
  have : ((σ : ℂ) + t * I) - (11 / 10 + t * I) = ((σ - 11 / 10 : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

open Classical in
/-- **B4 at `η = 1/10`.** For `‖s − (11/10 + it)‖ ≤ 1/5`, `s ≠ 1` and `L(s, χ) ≠ 0`,
`‖L′/L(s, χ) + 1_{χ=1}/(s − 1) − Σᶠ ρ, m(ρ)/(s − ρ)‖ ≤ K log(q(|t| + 2))`, the sum over the zeros
in `closedBall (11/10 + it) (2/5)`. Unconditional. -/
theorem lzero_logDeriv_tenth : ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (t : ℝ) (s : ℂ), ‖s - (11 / 10 + t * I)‖ ≤ 1 / 5 → s ≠ 1 →
    LFunction χ s ≠ 0 →
    ‖deriv (LFunction χ) s / LFunction χ s + (if χ = 1 then 1 / (s - 1) else 0) -
      ∑ᶠ ρ, (divisor (lzeroFn χ) (closedBall (11 / 10 + t * I : ℂ) (2 / 5)) ρ : ℂ) / (s - ρ)‖ ≤
      K * Real.log (q * (|t| + 2)) := by
  obtain ⟨K, hK, h⟩ := lzero_logDeriv
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨K * (1 + Real.log 10 / Real.log 2), by positivity, fun q _ χ t s hs hs1 hL => ?_⟩
  have hc : (1 + ((1 / 10 : ℝ) : ℂ) + t * I) = 11 / 10 + t * I := by push_cast; ring
  have h1 := h q χ (1 / 10) t (by norm_num) le_rfl s (by rw [hc]; exact hs) hs1 hL
  rw [hc] at h1
  refine h1.trans ?_
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hLq2 : Real.log 2 ≤ Real.log (q * (|t| + 2)) :=
    Real.log_le_log (by norm_num) (by nlinarith [abs_nonneg t])
  have h10 : Real.log (1 / (1 / 10 : ℝ)) = Real.log 10 := by norm_num
  have hl10 : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
  rw [h10]
  have : Real.log 10 ≤ Real.log 10 / Real.log 2 * Real.log (q * (|t| + 2)) := by
    calc Real.log 10 = Real.log 10 / Real.log 2 * Real.log 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hLq2 (by positivity)
  nlinarith

open Classical in
/-- **B5 (Koukoulopoulos, Lemma 12.2, in the form proved here).** For `1 < σ ≤ 6/5`,
`s = σ + it`, and any `m′` with `0 ≤ m′ ≤ m` (the multiplicities of the zeros of `L(s, χ)` in
`closedBall (11/10 + it) (2/5)`):
`−Re L′/L(s, χ) ≤ Re(1_{χ=1}/(s − 1)) − Σᶠ ρ, m′(ρ) Re(1/(s − ρ)) + K log(q(|t| + 2))`,
uniformly in `q`, `χ`, `t` and `σ`. Unconditional. -/
theorem lemma12_2 : ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (σ t : ℝ), 1 < σ → σ ≤ 6 / 5 → ∀ m' : ℂ → ℝ, (∀ ρ, 0 ≤ m' ρ) →
    (∀ ρ, m' ρ ≤ divisor (lzeroFn χ) (closedBall (11 / 10 + t * I : ℂ) (2 / 5)) ρ) →
    -(deriv (LFunction χ) (σ + t * I) / LFunction χ (σ + t * I)).re ≤
      (if χ = 1 then 1 / ((σ + t * I : ℂ) - 1) else 0).re -
        ∑ᶠ ρ, m' ρ * (1 / ((σ + t * I : ℂ) - ρ)).re + K * Real.log (q * (|t| + 2)) := by
  obtain ⟨K, hK, h⟩ := lzero_logDeriv_tenth
  refine ⟨K, hK, fun q _ χ σ t hσ hσ6 m' hm0 hm => ?_⟩
  set s : ℂ := σ + t * I with hsdef
  set V := closedBall (11 / 10 + t * I : ℂ) (2 / 5) with hV
  set D := divisor (lzeroFn χ) V with hD
  have hsre : s.re = σ := by simp [s]
  have hs1 : s ≠ 1 := by
    intro h1; have := congrArg Complex.re h1; rw [hsre] at this; simp at this; linarith
  have hL : LFunction χ s ≠ 0 :=
    LFunction_ne_zero_of_one_le_re χ (Or.inr hs1) (by rw [hsre]; linarith)
  have hE := h q χ t s (strip_mem_tenth_disc (by linarith) (by linarith)) hs1 hL
  -- the zeros: positive real part of `1/(s − ρ)`
  have hfin : D.support.Finite := D.finiteSupport (isCompact_closedBall _ _)
  set S := hfin.toFinset with hS
  have hpos : ∀ u ∈ S, 0 < (1 / (s - u)).re := by
    intro u hu
    have hDu : D u ≠ 0 := by simpa [S] using hu
    have hzero := eq_zero_of_divisor_ne_zero (lzeroFn_analyticOnNhd χ V) hDu
    have hure := lzeroFn_zero_re_lt_one χ hzero
    have hsu : (s - u).re = σ - u.re := by simp [hsre]
    have hne : s - u ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; rw [hsu] at this; simp at this; linarith
    rw [one_div, Complex.inv_re, hsu]
    exact div_pos (by linarith) (Complex.normSq_pos.mpr hne)
  have hsumD : (∑ᶠ ρ, (D ρ : ℂ) / (s - ρ)).re = ∑ u ∈ S, (D u : ℝ) * (1 / (s - u)).re := by
    rw [finsum_eq_sum_of_support_subset (s := S), Complex.re_sum]
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [show ((D u : ℤ) : ℂ) / (s - u) = ((D u : ℝ) : ℂ) * (1 / (s - u)) by push_cast; ring,
        Complex.re_ofReal_mul]
    · intro u hu
      rw [Function.mem_support] at hu
      rw [hS, Set.Finite.coe_toFinset, Function.mem_support]
      intro h0; apply hu; rw [h0]; simp
  have hsumm : ∑ᶠ ρ, m' ρ * (1 / (s - ρ)).re = ∑ u ∈ S, m' u * (1 / (s - u)).re := by
    apply finsum_eq_sum_of_support_subset
    intro u hu
    rw [Function.mem_support] at hu
    rw [hS, Set.Finite.coe_toFinset, Function.mem_support]
    intro h0; apply hu
    have h1 := hm u
    rw [show D u = 0 from h0] at h1
    have : m' u = 0 := le_antisymm (by exact_mod_cast h1) (hm0 u)
    rw [this, zero_mul]
  have hcmp : ∑ᶠ ρ, m' ρ * (1 / (s - ρ)).re ≤ (∑ᶠ ρ, (D ρ : ℂ) / (s - ρ)).re := by
    rw [hsumD, hsumm]
    exact Finset.sum_le_sum fun u hu =>
      mul_le_mul_of_nonneg_right (hm u) (hpos u hu).le
  set E := deriv (LFunction χ) s / LFunction χ s + (if χ = 1 then 1 / (s - 1) else 0) -
      ∑ᶠ ρ, (D ρ : ℂ) / (s - ρ) with hEdef
  have hA : deriv (LFunction χ) s / LFunction χ s =
      E - (if χ = 1 then 1 / (s - 1) else 0) + ∑ᶠ ρ, (D ρ : ℂ) / (s - ρ) := by
    rw [hEdef]; ring
  have hEre : -E.re ≤ K * Real.log (q * (|t| + 2)) := by
    have h1 := Complex.abs_re_le_norm E
    have h2 := neg_abs_le E.re
    linarith
  rw [hA, Complex.add_re, Complex.sub_re]
  linarith

end PsiQ2
