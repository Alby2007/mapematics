import PsiQ2.Analytic.LFunctionZeros

/-!
# The zero-free region for Dirichlet `L`-functions (Brief 87, Stage Z)

Unconditional: GSM 203 Theorem 12.3 (p. 119), Landau's Theorem 12.5 (p. 123) and Page's
Corollary 12.7 (p. 124), all with absolute constants and none using Siegel's theorem. The
possible exceptional zero is not excluded here.

The argument uses the classical positivity inequalities on `Re s > 1` (the reviewer's note 3 to
Brief 86 allows this in place of the book's distance function `D_σ`): with
`P(s, ψ) = -Re (L'/L)(s, ψ)`,
* `3 P(σ, χ₀) + 4 P(σ + iγ, χ) + P(σ + 2iγ, χ²) ⩾ 0`, from `3 + 4 cos θ + cos 2θ ⩾ 0`;
* `P(σ, χ₀) + P(σ, χ₁) + P(σ, χ₂) + P(σ, χ₁χ₂) ⩾ 0` for real `χ₁, χ₂`, from
  `(1 + χ₁(n))(1 + χ₂(n)) ⩾ 0`.
Each is read off the Dirichlet series of `-L'/L` (mathlib's `LSeries_twist_vonMangoldt_eq`).
The inputs from Briefs 85–86 are `logDeriv_LFunction_norm_le`, `vmSum_le_pole` and
`lemma12_2`.

Nothing about the distribution of primes follows from these statements by themselves.
-/

open Complex Metric Set Filter Topology MeromorphicOn DirichletCharacter

namespace PsiQ2

/-! ### WS1: the positivity inequalities on `Re s > 1` -/

/-- `P(s, ψ) = -Re (L'/L)(s, ψ)`. -/
noncomputable def negLogDerivRe {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (s : ℂ) : ℝ :=
  -(deriv (LFunction ψ) s / LFunction ψ s).re

/-- The coefficients `ψ(n) Λ(n)` of `-L'/L(s, ψ)`. -/
noncomputable def twistVM {q : ℕ} (ψ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  ψ n * (ArithmeticFunction.vonMangoldt n : ℂ)

/-- On `Re s > 1`, `-L'/L(s, ψ)` is the Dirichlet series of `ψ Λ`. -/
theorem zf_neg_logDeriv_eq {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 1 < s.re) :
    -(deriv (LFunction ψ) s / LFunction ψ s) = LSeries (twistVM ψ) s := by
  rw [lr_deriv_LFunction_eq ψ hs, LFunction_eq_LSeries ψ hs, ← neg_div]
  exact (LSeries_twist_vonMangoldt_eq ψ hs).symm

/-- `P(s, ψ)` as a sum of real parts of Dirichlet-series terms. -/
theorem zf_P_hasSum {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n => (LSeries.term (twistVM ψ) s n).re) (negLogDerivRe ψ s) := by
  have h := Complex.hasSum_re (LSeriesSummable_twist_vonMangoldt ψ hs).hasSum
  rw [negLogDerivRe, ← Complex.neg_re, zf_neg_logDeriv_eq ψ hs]
  exact h

theorem zf_norm_cpow_I {n : ℕ} (hn : n ≠ 0) (t : ℝ) : ‖(n : ℂ) ^ ((t : ℂ) * I)‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
  simp

/-- A term of the Dirichlet series at `σ + it`. -/
theorem zf_term_eq {q : ℕ} (ψ : DirichletCharacter ℂ q) {n : ℕ} (hn : n ≠ 0) (σ t : ℝ) :
    LSeries.term (twistVM ψ) ((σ : ℂ) + t * I) n =
      ((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ : ℝ) : ℂ) *
        (ψ n / (n : ℂ) ^ ((t : ℂ) * I)) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have he : (n : ℂ) ^ ((t : ℂ) * I) ≠ 0 := by
    intro h; have := zf_norm_cpow_I hn t; rw [h, norm_zero] at this; exact zero_ne_one this
  have hσ : (n : ℂ) ^ (σ : ℂ) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]; simp
  have hpos : (((n : ℝ) ^ σ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) σ).ne'
  rw [LSeries.term_of_ne_zero hn, cpow_add _ _ hn', twistVM, hσ]
  push_cast
  field_simp

/-- A term of the Dirichlet series at a real point. -/
theorem zf_term_re_real {q : ℕ} (ψ : DirichletCharacter ℂ q) {n : ℕ} (hn : n ≠ 0) (σ : ℝ) :
    (LSeries.term (twistVM ψ) (σ : ℂ) n).re =
      ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ * (ψ n).re := by
  have h := zf_term_eq ψ hn σ 0
  simp only [ofReal_zero, zero_mul, add_zero, cpow_zero, div_one] at h
  rw [h, Complex.re_ofReal_mul]

theorem zf_coef_nonneg (n : ℕ) (σ : ℝ) :
    0 ≤ ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ :=
  div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) σ)

/-- `3 + 4 cos θ + cos 2θ = 2 (1 + cos θ)² ⩾ 0`. -/
theorem zf_three_four_one_bracket {z : ℂ} (hz : ‖z‖ = 1) : 0 ≤ (3 + 4 * z + z ^ 2).re := by
  have h : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hz, one_pow]
  have : (3 + 4 * z + z ^ 2).re = 2 * (1 + z.re) ^ 2 := by
    simp only [add_re, mul_re, sq]
    norm_num
    nlinarith [h]
  rw [this]; positivity

theorem zf_cpow_two_I (n : ℕ) (γ : ℝ) :
    (n : ℂ) ^ (((2 * γ : ℝ) : ℂ) * I) = ((n : ℂ) ^ ((γ : ℂ) * I)) ^ 2 := by
  rw [show (((2 * γ : ℝ) : ℂ) * I) = ((2 : ℕ) : ℂ) * ((γ : ℂ) * I) by push_cast; ring,
    cpow_nat_mul]

/-- The termwise 3–4–1 inequality. -/
theorem zf_three_four_one_term {q : ℕ} (χ : DirichletCharacter ℂ q) (σ γ : ℝ) (n : ℕ) :
    0 ≤ 3 * (LSeries.term (twistVM (1 : DirichletCharacter ℂ q)) (σ : ℂ) n).re +
      4 * (LSeries.term (twistVM χ) ((σ : ℂ) + γ * I) n).re +
      (LSeries.term (twistVM (χ ^ 2)) ((σ : ℂ) + (2 * γ : ℝ) * I) n).re := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [zf_term_re_real _ hn, zf_term_eq _ hn, zf_term_eq _ hn, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, zf_cpow_two_I, MulChar.pow_apply' χ two_ne_zero]
  set A := ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ
  have hA : 0 ≤ A := zf_coef_nonneg n σ
  set e := (n : ℂ) ^ ((γ : ℂ) * I)
  have he : ‖e‖ = 1 := zf_norm_cpow_I hn γ
  have he0 : e ≠ 0 := by intro h; rw [h, norm_zero] at he; exact zero_ne_one he
  by_cases hu : IsUnit (n : ZMod q)
  · rw [MulChar.one_apply hu]
    have hz : ‖χ n / e‖ = 1 := by
      rw [norm_div, he, div_one]; exact DirichletCharacter.unit_norm_eq_one χ hu.unit
    have key := zf_three_four_one_bracket hz
    have : (χ n) ^ 2 / e ^ 2 = (χ n / e) ^ 2 := (div_pow _ _ _).symm
    rw [this]
    have h3 : 3 * (A * (1 : ℂ).re) + 4 * (A * (χ n / e).re) + A * ((χ n / e) ^ 2).re =
        A * (3 + 4 * (χ n / e) + (χ n / e) ^ 2).re := by
      simp only [add_re, mul_re, one_re]; norm_num; ring
    rw [h3]; exact mul_nonneg hA key
  · rw [MulChar.map_nonunit _ hu, MulChar.map_nonunit _ hu]
    simp

/-- **The 3–4–1 inequality.** For every `χ` mod `q`, real `γ` and `σ > 1`,
`3 P(σ, χ₀) + 4 P(σ + iγ, χ) + P(σ + 2iγ, χ²) ⩾ 0`. -/
theorem three_four_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {σ : ℝ} (hσ : 1 < σ)
    (γ : ℝ) :
    0 ≤ 3 * negLogDerivRe (1 : DirichletCharacter ℂ q) σ +
      4 * negLogDerivRe χ ((σ : ℂ) + γ * I) +
      negLogDerivRe (χ ^ 2) ((σ : ℂ) + (2 * γ : ℝ) * I) := by
  have h1 := zf_P_hasSum (1 : DirichletCharacter ℂ q) (s := (σ : ℂ)) (by simpa using hσ)
  have h2 := zf_P_hasSum χ (s := (σ : ℂ) + γ * I) (by simpa using hσ)
  have h3 := zf_P_hasSum (χ ^ 2) (s := (σ : ℂ) + (2 * γ : ℝ) * I) (by simpa using hσ)
  exact (((h1.mul_left 3).add (h2.mul_left 4)).add h3).nonneg
    (fun n => zf_three_four_one_term χ σ γ n)

/-- At a unit, a real character takes the values `±1`. -/
theorem zf_real_char_val {q : ℕ} {ψ : DirichletCharacter ℂ q} (hψ : ψ ^ 2 = 1) (n : ℕ) :
    ψ n = 0 ∨ ψ n = 1 ∨ ψ n = -1 :=
  (MulChar.isQuadratic_iff_sq_eq_one.mpr hψ) n

/-- The termwise pair inequality, from `(1 + χ₁(n))(1 + χ₂(n)) ⩾ 0`. -/
theorem zf_pair_term {q : ℕ} {χ₁ χ₂ : DirichletCharacter ℂ q} (h₁ : χ₁ ^ 2 = 1)
    (h₂ : χ₂ ^ 2 = 1) (σ : ℝ) (n : ℕ) :
    0 ≤ (LSeries.term (twistVM (1 : DirichletCharacter ℂ q)) (σ : ℂ) n).re +
      (LSeries.term (twistVM χ₁) (σ : ℂ) n).re + (LSeries.term (twistVM χ₂) (σ : ℂ) n).re +
      (LSeries.term (twistVM (χ₁ * χ₂)) (σ : ℂ) n).re := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  simp only [zf_term_re_real _ hn, MulChar.mul_apply]
  have hA := zf_coef_nonneg n σ
  by_cases hu : IsUnit (n : ZMod q)
  · rw [MulChar.one_apply hu]
    have key : 0 ≤ (1 : ℂ).re + (χ₁ n).re + (χ₂ n).re + (χ₁ n * χ₂ n).re := by
      rcases zf_real_char_val h₁ n with h | h | h
      · exact absurd h (by
          intro h0; have := DirichletCharacter.unit_norm_eq_one χ₁ hu.unit
          simp only [IsUnit.unit_spec] at this; rw [h0, norm_zero] at this; exact zero_ne_one this)
      all_goals rcases zf_real_char_val h₂ n with h' | h' | h' <;> norm_num [h, h']
    nlinarith [mul_nonneg hA key]
  · simp [MulChar.map_nonunit _ hu]

/-- **The pair inequality.** For real characters `χ₁, χ₂` mod `q` and `σ > 1`,
`P(σ, χ₀) + P(σ, χ₁) + P(σ, χ₂) + P(σ, χ₁χ₂) ⩾ 0`. -/
theorem pair_inequality {q : ℕ} [NeZero q] {χ₁ χ₂ : DirichletCharacter ℂ q} (h₁ : χ₁ ^ 2 = 1)
    (h₂ : χ₂ ^ 2 = 1) {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ negLogDerivRe (1 : DirichletCharacter ℂ q) σ + negLogDerivRe χ₁ σ +
      negLogDerivRe χ₂ σ + negLogDerivRe (χ₁ * χ₂) σ := by
  have hs : 1 < ((σ : ℂ)).re := by simpa using hσ
  exact ((((zf_P_hasSum 1 hs).add (zf_P_hasSum χ₁ hs)).add (zf_P_hasSum χ₂ hs)).add
    (zf_P_hasSum (χ₁ * χ₂) hs)).nonneg (fun n => zf_pair_term h₁ h₂ σ n)

/-- The pair inequality for characters of moduli `q₁, q₂`, both lifted to a common multiple `Q`
of their moduli. -/
theorem pair_inequality_lift {q₁ q₂ Q : ℕ} [NeZero Q] {χ₁ : DirichletCharacter ℂ q₁}
    {χ₂ : DirichletCharacter ℂ q₂} (h₁ : χ₁ ^ 2 = 1) (h₂ : χ₂ ^ 2 = 1) (hd₁ : q₁ ∣ Q)
    (hd₂ : q₂ ∣ Q) {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ negLogDerivRe (1 : DirichletCharacter ℂ Q) σ + negLogDerivRe (changeLevel hd₁ χ₁) σ +
      negLogDerivRe (changeLevel hd₂ χ₂) σ +
      negLogDerivRe (changeLevel hd₁ χ₁ * changeLevel hd₂ χ₂) σ :=
  pair_inequality (by rw [← map_pow, h₁, map_one]) (by rw [← map_pow, h₂, map_one]) hσ

/-- A real character against the principal one: `P(σ, χ₀) + P(σ, χ) ⩾ 0`. -/
theorem pair_inequality_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (h : χ ^ 2 = 1)
    {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ negLogDerivRe (1 : DirichletCharacter ℂ q) σ + negLogDerivRe χ σ := by
  have := pair_inequality h (one_pow 2) hσ
  rw [mul_one] at this
  linarith

/-- **The principal bound.** `|P(σ, ψ)| ⩽ 1/(σ - 1) + K` for every character, `1 < σ ⩽ 2`. -/
theorem principal_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q)
    (σ : ℝ), 1 < σ → σ ≤ 2 → negLogDerivRe ψ σ ≤ 1 / (σ - 1) + K := by
  obtain ⟨K, hK, hb⟩ := vmSum_le_pole
  refine ⟨K, hK, fun q _ ψ σ h1 h2 => ?_⟩
  have hn := logDeriv_LFunction_norm_le ψ (s := (σ : ℂ)) (by simpa using h1)
  simp only [ofReal_re] at hn
  have := hb σ h1 h2
  have hre := Complex.abs_re_le_norm (deriv (LFunction ψ) σ / LFunction ψ σ)
  rw [negLogDerivRe]
  linarith [neg_le_abs (deriv (LFunction ψ) σ / LFunction ψ σ).re]

/-! ### The lift to a multiple modulus -/

/-- One Euler factor. -/
noncomputable def eulerFactor {q : ℕ} (χ : DirichletCharacter ℂ q) (p : ℕ) (z : ℂ) : ℂ :=
  1 - χ p * (p : ℂ) ^ (-z)

/-- The derivative of an Euler factor `1 - χ(p) p^{-z}`. -/
theorem zf_euler_factor_hasDerivAt {q : ℕ} (χ : DirichletCharacter ℂ q) {p : ℕ} (hp : p ≠ 0)
    (s : ℂ) :
    HasDerivAt (eulerFactor χ p)
      (χ p * ((p : ℂ) ^ (-s) * Complex.log p)) s := by
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have h : HasDerivAt (fun z : ℂ => (p : ℂ) ^ (-z)) ((p : ℂ) ^ (-s) * Complex.log p * (-1)) s :=
    ((hasDerivAt_id' s).neg).const_cpow (Or.inl hp')
  have h2 := (h.const_mul (χ p)).const_sub 1
  convert h2 using 1
  · rfl
  · ring

theorem zf_euler_small {q : ℕ} (χ : DirichletCharacter ℂ q) {p : ℕ} (hp : 2 ≤ p) {s : ℂ}
    (hs : 1 < s.re) : ‖χ p * (p : ℂ) ^ (-s)‖ ≤ 1 / 2 := by
  have hp0 : 0 < p := by omega
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp0, neg_re]
  have h1 : ((p : ℝ)) ^ (-s.re) ≤ (p : ℝ) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ p)) (by linarith)
  have h2 : (p : ℝ) ^ (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.rpow_neg_one]
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have h3 := DirichletCharacter.norm_le_one χ (p : ZMod q)
  calc ‖χ p‖ * (p : ℝ) ^ (-s.re) ≤ 1 * (1 / 2) :=
        mul_le_mul h3 (h1.trans h2) (by positivity) zero_le_one
    _ = 1 / 2 := one_mul _

theorem zf_euler_logDeriv_le {q : ℕ} (χ : DirichletCharacter ℂ q) {p : ℕ} (hp : p.Prime)
    {s : ℂ} (hs : 1 < s.re) :
    ‖logDeriv (eulerFactor χ p) s‖ ≤ Real.log p := by
  have hp2 := hp.two_le
  have hsm := zf_euler_small χ hp2 hs
  rw [logDeriv_apply, (zf_euler_factor_hasDerivAt χ hp.ne_zero s).deriv, eulerFactor]
  have hden : 1 / 2 ≤ ‖1 - χ p * (p : ℂ) ^ (-s)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (χ p * (p : ℂ) ^ (-s))
    rw [norm_one] at this; linarith
  have hlog : ‖Complex.log (p : ℂ)‖ = Real.log p := by
    rw [← Complex.natCast_log, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le))]
  have hnum : ‖χ p * ((p : ℂ) ^ (-s) * Complex.log p)‖ ≤ 1 / 2 * Real.log p := by
    rw [← mul_assoc, norm_mul, hlog]
    exact mul_le_mul_of_nonneg_right hsm (Real.log_nonneg (by exact_mod_cast hp.one_le))
  rw [norm_div, div_le_iff₀ (by linarith)]
  calc ‖χ p * ((p : ℂ) ^ (-s) * Complex.log p)‖ ≤ 1 / 2 * Real.log p := hnum
    _ ≤ Real.log p * ‖1 - χ p * (p : ℂ) ^ (-s)‖ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hden (Real.log_nonneg (by exact_mod_cast hp.one_le))

theorem zf_sum_log_primeFactors_le (Q : ℕ) [NeZero Q] :
    ∑ p ∈ Q.primeFactors, Real.log p ≤ Real.log Q := by
  have hQ : Q ≠ 0 := NeZero.ne Q
  rw [← Real.log_prod (fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  have hd := Nat.prod_primeFactors_dvd Q
  have hle : ∏ p ∈ Q.primeFactors, p ≤ Q := Nat.le_of_dvd (Nat.pos_of_ne_zero hQ) hd
  have hpos : 0 < ∏ p ∈ Q.primeFactors, (p : ℝ) := Finset.prod_pos (fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)
  exact Real.log_le_log hpos (by rw [← Nat.cast_prod]; exact_mod_cast hle)

/-- **The lift.** Lifting `χ` mod `q` to a multiple modulus `Q` changes `L'/L` on `Re s > 1` by
at most `∑_{p ∣ Q} log p ⩽ log Q` (each Euler factor contributes `log p / (p^σ - 1) ⩽ log p`). -/
theorem lift_logDeriv_bound {q Q : ℕ} [NeZero q] [NeZero Q] (h : q ∣ Q)
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    ‖deriv (LFunction (changeLevel h χ)) s / LFunction (changeLevel h χ) s -
        deriv (LFunction χ) s / LFunction χ s‖ ≤ Real.log Q := by
  have hs1 : s ≠ 1 := by intro h1; rw [h1, one_re] at hs; exact lt_irrefl _ hs
  have heq : LFunction (changeLevel h χ) =ᶠ[𝓝 s]
      (fun z => LFunction χ z * ∏ p ∈ Q.primeFactors, eulerFactor χ p z) := by
    filter_upwards [eventually_ne_nhds hs1] with z hz
    rw [LFunction_changeLevel h χ (Or.inr hz)]; rfl
  have hL : LFunction χ s ≠ 0 := LFunction_ne_zero_of_one_le_re χ (Or.inr hs1) hs.le
  have hF : ∀ p ∈ Q.primeFactors, eulerFactor χ p s ≠ 0 := by
    intro p hp h0
    have := zf_euler_small χ (Nat.prime_of_mem_primeFactors hp).two_le hs
    have h1 : χ p * (p : ℂ) ^ (-s) = 1 := by rw [eulerFactor] at h0; linear_combination -h0
    rw [h1, norm_one] at this; norm_num at this
  have hGs : (∏ p ∈ Q.primeFactors, eulerFactor χ p s) ≠ 0 := Finset.prod_ne_zero_iff.mpr hF
  have hdL : DifferentiableAt ℂ (LFunction χ) s := differentiableAt_LFunction χ s (Or.inl hs1)
  have hdF : ∀ p ∈ Q.primeFactors, DifferentiableAt ℂ (eulerFactor χ p) s := fun p hp =>
    (zf_euler_factor_hasDerivAt χ (Nat.prime_of_mem_primeFactors hp).ne_zero s).differentiableAt
  have hdG : DifferentiableAt ℂ (fun z => ∏ p ∈ Q.primeFactors, eulerFactor χ p z) s :=
    DifferentiableAt.fun_finsetProd hdF
  have h1 : deriv (LFunction (changeLevel h χ)) s / LFunction (changeLevel h χ) s =
      logDeriv (fun z => LFunction χ z * ∏ p ∈ Q.primeFactors, eulerFactor χ p z) s := by
    rw [logDeriv_apply, Filter.EventuallyEq.deriv_eq heq, heq.eq_of_nhds]
  have h2 : logDeriv (fun z => ∏ p ∈ Q.primeFactors, eulerFactor χ p z) s =
      ∑ p ∈ Q.primeFactors, logDeriv (eulerFactor χ p) s :=
    logDeriv_fun_prod hF hdF
  have h3 := logDeriv_mul (f := LFunction χ)
    (g := fun z => ∏ p ∈ Q.primeFactors, eulerFactor χ p z) s hL hGs hdL hdG
  rw [h1, show (fun z => LFunction χ z * ∏ p ∈ Q.primeFactors, eulerFactor χ p z) =
    LFunction χ * (fun z => ∏ p ∈ Q.primeFactors, eulerFactor χ p z) from rfl, h3,
    ← logDeriv_apply, add_sub_cancel_left, h2]
  calc ‖∑ p ∈ Q.primeFactors, logDeriv (eulerFactor χ p) s‖
      ≤ ∑ p ∈ Q.primeFactors, ‖logDeriv (eulerFactor χ p) s‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ Q.primeFactors, Real.log p := Finset.sum_le_sum (fun p hp =>
        zf_euler_logDeriv_le χ (Nat.prime_of_mem_primeFactors hp) hs)
    _ ≤ Real.log Q := zf_sum_log_primeFactors_le Q

end PsiQ2
