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

open Complex Metric Set Filter Topology MeromorphicOn DirichletCharacter ComplexConjugate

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

/-! ### Tools for Z1: Lemma 12.2 in the forms used, conjugation, and divisors -/

/-- The constant of `lemma12_2`. -/
noncomputable def zfK : ℝ := Classical.choose lemma12_2

theorem zfK_pos : 0 < zfK := (Classical.choose_spec lemma12_2).1

/-- The constant of `principal_bound`. -/
noncomputable def zfK0 : ℝ := Classical.choose principal_bound

theorem zfK0_nonneg : 0 ≤ zfK0 := (Classical.choose_spec principal_bound).1

theorem zf_principal {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) {σ : ℝ} (h1 : 1 < σ)
    (h2 : σ ≤ 2) : negLogDerivRe ψ σ ≤ 1 / (σ - 1) + zfK0 :=
  (Classical.choose_spec principal_bound).2 q ψ σ h1 h2

open Classical in
/-- `lemma12_2` with `P`. -/
theorem zf_l122 {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) {σ : ℝ} (h1 : 1 < σ)
    (h2 : σ ≤ 6 / 5) (t : ℝ) (m' : ℂ → ℝ) (hm0 : ∀ ρ, 0 ≤ m' ρ)
    (hm : ∀ ρ, m' ρ ≤ divisor (lzeroFn ψ) (closedBall (11 / 10 + t * I : ℂ) (2 / 5)) ρ) :
    negLogDerivRe ψ ((σ : ℂ) + t * I) ≤
      (if ψ = 1 then 1 / ((σ + t * I : ℂ) - 1) else 0).re -
        ∑ᶠ ρ, m' ρ * (1 / ((σ + t * I : ℂ) - ρ)).re + zfK * Real.log (q * (|t| + 2)) :=
  (Classical.choose_spec lemma12_2).2 q ψ σ t h1 h2 m' hm0 hm

theorem zf_re_one_div (σ t : ℝ) (ρ : ℂ) :
    (1 / ((σ + t * I : ℂ) - ρ)).re = (σ - ρ.re) / ((σ - ρ.re) ^ 2 + (t - ρ.im) ^ 2) := by
  rw [one_div, Complex.inv_re, Complex.normSq_apply]
  simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, sub_im, add_im, mul_im, zero_add]
  ring

/-- The order of `lzeroFn χ` is finite everywhere. -/
theorem zf_order_ne_top {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (ρ : ℂ) :
    analyticOrderAt (lzeroFn χ) ρ ≠ ⊤ := by
  refine (lzeroFn_analyticOnNhd χ univ).analyticOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (mem_univ 1) (mem_univ ρ) ?_
  rw [((lzeroFn_analyticOnNhd χ univ) 1 trivial).analyticOrderAt_eq_zero.mpr
    (lzeroFn_at_one_ne_zero χ)]
  exact ENat.zero_ne_top

/-- A zero of order at least `n` in the disc gives divisor at least `n`. -/
theorem zf_divisor_ge {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {c : ℂ} {r : ℝ} {ρ : ℂ}
    (hρ : ρ ∈ closedBall c r) {n : ℕ} (hn : (n : ℕ∞) ≤ analyticOrderAt (lzeroFn χ) ρ) :
    (n : ℤ) ≤ divisor (lzeroFn χ) (closedBall c r) ρ := by
  rw [divisor_apply (lzeroFn_analyticOnNhd χ _).meromorphicOn hρ,
    ((lzeroFn_analyticOnNhd χ univ) ρ trivial).meromorphicOrderAt_eq]
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (zf_order_ne_top χ ρ)
  rw [← hk] at hn ⊢
  simp only [ENat.map_natCast, WithTop.untop₀_coe]
  exact_mod_cast hn

theorem zf_order_ge_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {ρ : ℂ} (h1 : ρ ≠ 1)
    (hz : LFunction χ ρ = 0) : (1 : ℕ∞) ≤ analyticOrderAt (lzeroFn χ) ρ := by
  rw [Order.one_le_iff_ne_zero, analyticOrderAt_ne_zero]
  exact ⟨(lzeroFn_analyticOnNhd χ univ) ρ trivial, (lzeroFn_eq_zero_iff χ h1).mpr hz⟩

theorem zf_divisor_nonneg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (c : ℂ) (r : ℝ)
    (ρ : ℂ) : (0 : ℝ) ≤ divisor (lzeroFn χ) (closedBall c r) ρ := by
  exact_mod_cast (lzeroFn_analyticOnNhd χ (closedBall c r)).divisor_nonneg ρ

/-- `m'` concentrated at one zero. -/
theorem zf_single_weight {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {c : ℂ} {r : ℝ}
    {ρ : ℂ} (hρ : ρ ∈ closedBall c r) (h1 : ρ ≠ 1) (hz : LFunction χ ρ = 0) (z : ℂ) :
    (if z = ρ then (1 : ℝ) else 0) ≤ divisor (lzeroFn χ) (closedBall c r) z := by
  split_ifs with h
  · subst h; exact_mod_cast zf_divisor_ge χ hρ (n := 1) (by exact_mod_cast zf_order_ge_one χ h1 hz)
  · exact zf_divisor_nonneg χ c r z

theorem zf_finsum_single (f : ℂ → ℝ) (ρ : ℂ) (a : ℝ) :
    ∑ᶠ z, (if z = ρ then a else 0) * f z = a * f ρ := by
  rw [finsum_eq_single _ ρ (fun z hz => by simp [hz])]
  simp

theorem zf_finsum_pair (f : ℂ → ℝ) {ρ₁ ρ₂ : ℂ} (h : ρ₁ ≠ ρ₂) :
    ∑ᶠ z, (if z = ρ₁ ∨ z = ρ₂ then (1 : ℝ) else 0) * f z = f ρ₁ + f ρ₂ := by
  rw [finsum_eq_sum_of_support_subset (s := {ρ₁, ρ₂}) _ (fun z hz => by
    simp only [Function.mem_support, ne_eq, ite_mul, one_mul, zero_mul] at hz
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]
    by_contra hc; exact hz (by simp [hc])), Finset.sum_pair h]
  simp [h.symm]

/-- The real points of the disc used on the real axis. -/
theorem zf_mem_ball_re {ρ : ℂ} (h1 : 7 / 10 ≤ ρ.re) (h2 : ρ.re ≤ 3 / 2) :
    ρ ∈ closedBall ((11 / 10 : ℂ) + ρ.im * I) (2 / 5) := by
  rw [mem_closedBall, dist_eq_norm]
  have : ρ - ((11 / 10 : ℂ) + ρ.im * I) = ((ρ.re - 11 / 10 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

theorem zf_mem_ball_near {ρ : ℂ} (h1 : 9 / 10 ≤ ρ.re) (h2 : ρ.re ≤ 1) (h3 : |ρ.im| ≤ 1 / 10) :
    ρ ∈ closedBall (11 / 10 : ℂ) (2 / 5) := by
  rw [mem_closedBall, dist_eq_norm]
  have h := Complex.norm_le_abs_re_add_abs_im (ρ - 11 / 10)
  have hre : (ρ - 11 / 10).re = ρ.re - 11 / 10 := by simp
  have him : (ρ - 11 / 10).im = ρ.im := by simp
  rw [hre, him] at h
  have : |ρ.re - 11 / 10| ≤ 1 / 5 := by rw [abs_le]; constructor <;> linarith
  linarith

theorem zf_real_char_conj {q : ℕ} {ψ : DirichletCharacter ℂ q} (hψ : ψ ^ 2 = 1) (n : ℕ) :
    conj (ψ n) = ψ n := by
  rcases zf_real_char_val hψ n with h | h | h <;> rw [h] <;> simp

theorem zf_term_conj {q : ℕ} {ψ : DirichletCharacter ℂ q} (hψ : ψ ^ 2 = 1) (z : ℂ) (n : ℕ) :
    conj (LSeries.term (fun n => ψ n) (conj z) n) = LSeries.term (fun n => ψ n) z n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀, zf_real_char_conj hψ,
    cpow_conj _ _ (by rw [natCast_arg]; exact Real.pi_ne_zero.symm), Complex.conj_conj]
  simp

theorem zf_LSeries_conj {q : ℕ} [NeZero q] {ψ : DirichletCharacter ℂ q} (hψ : ψ ^ 2 = 1)
    {z : ℂ} (hz : 1 < z.re) : conj (LFunction ψ (conj z)) = LFunction ψ z := by
  have hz' : 1 < (conj z).re := by simpa using hz
  rw [LFunction_eq_LSeries ψ hz', LFunction_eq_LSeries ψ hz]
  show conj (∑' n, LSeries.term (fun n => ψ n) (conj z) n) = ∑' n, LSeries.term (fun n => ψ n) z n
  rw [conj_tsum]
  exact tsum_congr (zf_term_conj hψ z)

/-- **Conjugation symmetry.** For a real non-principal `ψ`, `L(s̄, ψ) = conj L(s, ψ)`. -/
theorem zf_LFunction_conj {q : ℕ} [NeZero q] {ψ : DirichletCharacter ℂ q} (hψ : ψ ^ 2 = 1)
    (h1 : ψ ≠ 1) (s : ℂ) : LFunction ψ (conj s) = conj (LFunction ψ s) := by
  have hdiff : Differentiable ℂ (LFunction ψ) := differentiable_LFunction h1
  have hg : Differentiable ℂ (fun z => conj (LFunction ψ (conj z))) := by
    intro z
    have := (hdiff (conj z)).conj_conj
    simpa [Function.comp_def] using this
  have heq : Set.EqOn (LFunction ψ) (fun z => conj (LFunction ψ (conj z))) univ := by
    have hA : AnalyticOnNhd ℂ (LFunction ψ) univ := fun z _ => hdiff.analyticAt z
    have hB : AnalyticOnNhd ℂ (fun z => conj (LFunction ψ (conj z))) univ :=
      fun z _ => hg.analyticAt z
    refine hA.eqOn_of_preconnected_of_eventuallyEq hB isPreconnected_univ (mem_univ 2) ?_
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [hopen.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    exact (zf_LSeries_conj hψ hz).symm
  have := heq (mem_univ (conj s))
  simp only [Complex.conj_conj] at this
  rw [this]

theorem zf_conj_zero {q : ℕ} [NeZero q] {ψ : DirichletCharacter ℂ q} (hψ : ψ ^ 2 = 1)
    (h1 : ψ ≠ 1) {ρ : ℂ} (hz : LFunction ψ ρ = 0) : LFunction ψ (conj ρ) = 0 := by
  rw [zf_LFunction_conj hψ h1, hz, map_zero]

/-- **The pole of `ζ`.** `ζ` has no zeros in a punctured disc about `1`. -/
theorem zeta_punctured_disc : ∃ r : ℝ, 0 < r ∧ ∀ s : ℂ, s ≠ 1 → ‖s - 1‖ < r →
    riemannZeta s ≠ 0 := by
  have h := riemannZeta_residue_one.eventually_ne one_ne_zero
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨r, hr, h⟩ := h
  refine ⟨r, hr, fun s hs1 hs => ?_⟩
  have := h (by rwa [dist_eq_norm]) (Set.mem_compl_singleton_iff.mpr hs1)
  exact right_ne_zero_of_mul this

/-- The radius of `zeta_punctured_disc`. -/
noncomputable def zfR : ℝ := Classical.choose zeta_punctured_disc

theorem zfR_pos : 0 < zfR := (Classical.choose_spec zeta_punctured_disc).1

theorem zf_zeta_ne_zero {s : ℂ} (h1 : s ≠ 1) (h : ‖s - 1‖ < zfR) : riemannZeta s ≠ 0 :=
  (Classical.choose_spec zeta_punctured_disc).2 s h1 h

/-- A zero of `L(s, χ₀)` with `Re s > 0` and `s ≠ 1` is a zero of `ζ`. -/
theorem zf_principal_zero_zeta {q : ℕ} [NeZero q] {ρ : ℂ} (h1 : ρ ≠ 1) (hre : 0 < ρ.re)
    (hz : LFunction (1 : DirichletCharacter ℂ q) ρ = 0) : riemannZeta ρ = 0 := by
  have h : LFunction (1 : DirichletCharacter ℂ q) ρ =
      (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-ρ))) * riemannZeta ρ :=
    LFunctionTrivChar_eq_mul_riemannZeta h1
  rw [hz] at h
  rcases mul_eq_zero.mp h.symm with h0 | h0
  · exfalso
    obtain ⟨p, hp, hp0⟩ := Finset.prod_eq_zero_iff.mp h0
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    have hlt : ‖(p : ℂ) ^ (-ρ)‖ < 1 := by
      rw [Complex.norm_natCast_cpow_of_pos (by omega), neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < p))
        (by linarith)
    have : (p : ℂ) ^ (-ρ) = 1 := by linear_combination -hp0
    rw [this, norm_one] at hlt; exact lt_irrefl _ hlt
  · exact h0

/-! ### Z1: constants and elementary inequalities -/

/-- `K₁ = 6 K₀ + 6 K`, the error constant of the combined inequalities. -/
noncomputable def zfK1 : ℝ := 6 * zfK0 + 6 * zfK

theorem zfK1_nonneg : 0 ≤ zfK1 := by unfold zfK1; linarith [zfK0_nonneg, zfK_pos]

/-- `M = 10 + 4 K₁ + 10 / r`; the region's constant is `c₁ = 1 / M²` (halved for `q ⩾ 3`). -/
noncomputable def zfM : ℝ := 10 + 4 * zfK1 + 10 / zfR

theorem zfM_ge : 10 + 4 * zfK1 ≤ zfM := by
  unfold zfM; linarith [div_pos (by norm_num : (0 : ℝ) < 10) zfR_pos]

theorem zfM_pos : 0 < zfM := by linarith [zfM_ge, zfK1_nonneg]

theorem zfM_R : 10 / zfM ≤ zfR := by
  have h : 10 / zfR ≤ zfM := by unfold zfM; linarith [zfK1_nonneg]
  rw [div_le_iff₀ zfR_pos] at h
  rw [div_le_iff₀ zfM_pos]; linarith

theorem zf_q_ge_one (q : ℕ) [NeZero q] : (1 : ℝ) ≤ q := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)

theorem zf_log_ge_half (q : ℕ) [NeZero q] (t : ℝ) : 1 / 2 ≤ Real.log (q * (|t| + 2)) := by
  have hq := zf_q_ge_one q
  have h2 : (2 : ℝ) ≤ q * (|t| + 2) := by nlinarith [abs_nonneg t]
  have := Real.log_le_log (by norm_num) h2
  linarith [Real.log_two_gt_d9]

theorem zf_log_zero_le (q : ℕ) [NeZero q] (t : ℝ) :
    Real.log (q * 2) ≤ Real.log (q * (|t| + 2)) := by
  have hq := zf_q_ge_one q
  exact Real.log_le_log (by positivity) (by nlinarith [abs_nonneg t])

theorem zf_log_two_t (q : ℕ) [NeZero q] (t : ℝ) :
    Real.log (q * (|2 * t| + 2)) ≤ 2 * Real.log (q * (|t| + 2)) := by
  have hq := zf_q_ge_one q
  have hX : (2 : ℝ) ≤ q * (|t| + 2) := by nlinarith [abs_nonneg t]
  rw [← Real.log_rpow (by linarith) 2]
  apply Real.log_le_log (by positivity)
  rw [abs_mul, abs_two, Real.rpow_two]
  nlinarith [abs_nonneg t]

theorem zf_delta_pos {M ℓ : ℝ} (hM : 0 < M) (hℓ : 0 < ℓ) : 0 < 1 / (M * ℓ) := by positivity

theorem zf_delta_le {M ℓ : ℝ} (hM : 10 ≤ M) (hℓ : 1 / 2 ≤ ℓ) : 1 / (M * ℓ) ≤ 1 / 5 := by
  rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]; nlinarith

theorem zf_delta_mul {M ℓ : ℝ} (hM : 0 < M) (hℓ : 0 < ℓ) : 1 / (M * ℓ) * (M * ℓ) = 1 := by
  field_simp

theorem zf_beta_near {M ℓ β : ℝ} (hM : 10 ≤ M) (hℓ : 1 / 2 ≤ ℓ)
    (hβ : 1 - β ≤ 1 / (M ^ 2 * ℓ)) : 1 - β ≤ 1 / 50 := by
  have : 1 / (M ^ 2 * ℓ) ≤ 1 / 50 := by
    rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]; nlinarith
  linarith

theorem zf_u_bound {M ℓ β : ℝ} (hM : 0 < M) (hℓ : 0 < ℓ) (hβ : 1 - β ≤ 1 / (M ^ 2 * ℓ)) :
    (1 + 1 / (M * ℓ) - β) * (M ^ 2 * ℓ) ≤ M + 1 := by
  have h1 : (1 - β) * (M ^ 2 * ℓ) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hβ
  have h2 : 1 / (M * ℓ) * (M ^ 2 * ℓ) = M := by field_simp
  nlinarith

theorem zf_inv_ge {u X Y : ℝ} (hu : 0 < u) (h : u * X ≤ Y) : X ≤ Y * (1 / u) := by
  rw [mul_one_div, le_div_iff₀ hu]; linarith

/-- The numerical contradiction for the 3–4–1 case. -/
theorem zf_num_341 {M K ℓ u : ℝ} (hK : 0 ≤ K) (hM : 9 + 4 * K ≤ M) (hℓ : 0 < ℓ) (hu : 0 < u)
    (hu' : u * (M ^ 2 * ℓ) ≤ M + 1) (h : 4 * (1 / u) ≤ (7 / 2 * M + K) * ℓ) : False := by
  have hX := zf_inv_ge hu hu'
  have h1 : 4 * (M ^ 2 * ℓ) ≤ (M + 1) * ((7 / 2 * M + K) * ℓ) := by
    calc 4 * (M ^ 2 * ℓ) ≤ 4 * ((M + 1) * (1 / u)) := by linarith
      _ = (M + 1) * (4 * (1 / u)) := by ring
      _ ≤ (M + 1) * ((7 / 2 * M + K) * ℓ) :=
          mul_le_mul_of_nonneg_left h (by linarith)
  have h2 : 4 * M ^ 2 ≤ (M + 1) * (7 / 2 * M + K) := by
    have : ℓ * (4 * M ^ 2) ≤ ℓ * ((M + 1) * (7 / 2 * M + K)) := by nlinarith
    exact le_of_mul_le_mul_left this hℓ
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ M - 9 - 4 * K) (by linarith : (0 : ℝ) ≤ M),
    mul_nonneg hK (by linarith : (0 : ℝ) ≤ M)]

/-- The numerical contradiction for two zeros on the real axis. -/
theorem zf_num_pair {M K ℓ u₁ u₂ : ℝ} (hK : 0 ≤ K) (hM : 3 + 3 * K ≤ M) (hℓ : 0 < ℓ)
    (hu₁ : 0 < u₁) (hu₁' : u₁ * (M ^ 2 * ℓ) ≤ M + 1) (hu₂ : 0 < u₂)
    (hu₂' : u₂ * (M ^ 2 * ℓ) ≤ M + 1) (h : 1 / u₁ + 1 / u₂ ≤ (M + K) * ℓ) : False := by
  have hX₁ := zf_inv_ge hu₁ hu₁'
  have hX₂ := zf_inv_ge hu₂ hu₂'
  have h1 : 2 * (M ^ 2 * ℓ) ≤ (M + 1) * ((M + K) * ℓ) := by
    calc 2 * (M ^ 2 * ℓ) ≤ (M + 1) * (1 / u₁ + 1 / u₂) := by linarith
      _ ≤ (M + 1) * ((M + K) * ℓ) := mul_le_mul_of_nonneg_left h (by linarith)
  have h2 : 2 * M ^ 2 ≤ (M + 1) * (M + K) := by
    have : ℓ * (2 * M ^ 2) ≤ ℓ * ((M + 1) * (M + K)) := by nlinarith
    exact le_of_mul_le_mul_left this hℓ
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ M - 3 - 3 * K) (by linarith : (0 : ℝ) ≤ M),
    mul_nonneg hK (by linarith : (0 : ℝ) ≤ M)]

/-- The numerical contradiction for a pair of conjugate zeros near the real axis. -/
theorem zf_num_conj {M K ℓ u δ γ : ℝ} (hK : 0 ≤ K) (hM : 10 + 4 * K ≤ M) (hℓ : 0 < ℓ)
    (hδ : δ * (M * ℓ) = 1) (hδu : δ ≤ u) (hu' : u * (M ^ 2 * ℓ) ≤ M + 1)
    (hγ : 4 * γ ^ 2 ≤ δ ^ 2) (h : 2 * u / (u ^ 2 + γ ^ 2) ≤ (M + K) * ℓ) : False := by
  have hMp : 0 < M := by linarith
  have hδp : 0 < δ := by
    by_contra hc
    have : δ * (M * ℓ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hc) (by positivity)
    linarith
  have hup : 0 < u := lt_of_lt_of_le hδp hδu
  have hden : 0 < u ^ 2 + γ ^ 2 := by positivity
  have h1 : 2 * u ≤ (M + K) * ℓ * (u ^ 2 + γ ^ 2) := by rwa [div_le_iff₀ hden] at h
  -- multiply by `δ M`, using `δ M ℓ = 1`
  have h2 : 2 * u * (δ * M) ≤ (M + K) * (u ^ 2 + γ ^ 2) := by
    have : (M + K) * ℓ * (u ^ 2 + γ ^ 2) * (δ * M) = (M + K) * (u ^ 2 + γ ^ 2) * (δ * (M * ℓ)) :=
      by ring
    rw [hδ, mul_one] at this
    nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ δ * M)]
  -- `u M ⩽ δ (M + 1)`
  have h3 : u * M ≤ δ * (M + 1) := by
    have : u * (M ^ 2 * ℓ) * δ = u * M * (δ * (M * ℓ)) := by ring
    rw [hδ, mul_one] at this
    nlinarith [mul_le_mul_of_nonneg_right hu' hδp.le]
  have h4 : M * (u ^ 2 + γ ^ 2) ≤ u * δ * (5 / 4 * M + 1) := by
    nlinarith [mul_le_mul_of_nonneg_left h3 hup.le, mul_le_mul_of_nonneg_left hδu hδp.le]
  have h5 : 2 * M ^ 2 * (u * δ) ≤ (M + K) * (5 / 4 * M + 1) * (u * δ) := by
    nlinarith [mul_le_mul_of_nonneg_left h4 (by linarith : (0 : ℝ) ≤ M + K)]
  have h6 : 2 * M ^ 2 ≤ (M + K) * (5 / 4 * M + 1) := le_of_mul_le_mul_right h5 (by positivity)
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ M - 10 - 4 * K) (by linarith : (0 : ℝ) ≤ M),
    mul_nonneg hK (by linarith : (0 : ℝ) ≤ M)]

theorem zf_log_two_ge_half (q : ℕ) [NeZero q] : 1 / 2 ≤ Real.log (q * 2) := by
  simpa using zf_log_ge_half q 0

theorem zf_re_one_div_ofReal (σ β : ℝ) : (1 / ((σ : ℂ) - β)).re = 1 / (σ - β) := by
  rw [← Complex.ofReal_sub, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]

theorem zf_re_one_div_real (σ : ℝ) (ρ : ℂ) :
    (1 / ((σ : ℂ) - ρ)).re = (σ - ρ.re) / ((σ - ρ.re) ^ 2 + ρ.im ^ 2) := by
  have := zf_re_one_div σ 0 ρ
  simpa using this

theorem zf_inv_delta (M ℓ : ℝ) : 1 / (1 + 1 / (M * ℓ) - 1) = M * ℓ := by
  rw [add_sub_cancel_left, one_div_one_div]

/-! ### Z1: the cases of the proof of Theorem 12.3 -/

open Classical in
/-- No zero in the disc: `P(σ + it, ψ) ⩽ K log(q(|t| + 2))` for non-principal `ψ`. -/
theorem zf_P_none {q : ℕ} [NeZero q] {ψ : DirichletCharacter ℂ q} (hψ : ψ ≠ 1) {σ : ℝ}
    (h1 : 1 < σ) (h2 : σ ≤ 6 / 5) (t : ℝ) :
    negLogDerivRe ψ ((σ : ℂ) + t * I) ≤ zfK * Real.log (q * (|t| + 2)) := by
  have h := zf_l122 ψ h1 h2 t (fun _ => 0) (fun _ => le_refl 0)
    (fun z => zf_divisor_nonneg ψ _ _ z)
  simp only [hψ, ↓reduceIte, zero_re, zero_mul, finsum_zero, sub_zero, zero_add] at h
  exact h

open Classical in
/-- One zero `ρ`, at its own height. -/
theorem zf_P_single {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) {σ : ℝ} (h1 : 1 < σ)
    (h2 : σ ≤ 6 / 5) {ρ : ℂ} (hρ1 : ρ ≠ 1) (hz : LFunction ψ ρ = 0) (hre1 : 7 / 10 ≤ ρ.re)
    (hre2 : ρ.re < 1) :
    negLogDerivRe ψ ((σ : ℂ) + ρ.im * I) ≤
      (if ψ = 1 then 1 / ((σ + ρ.im * I : ℂ) - 1) else 0).re - 1 / (σ - ρ.re) +
        zfK * Real.log (q * (|ρ.im| + 2)) := by
  have hball := zf_mem_ball_re hre1 (by linarith)
  have h := zf_l122 ψ h1 h2 ρ.im (fun z => if z = ρ then 1 else 0)
    (fun z => by split_ifs <;> norm_num) (zf_single_weight ψ hball hρ1 hz)
  simp only [zf_finsum_single, one_mul] at h
  rw [zf_re_one_div, sub_self] at h
  have hne : σ - ρ.re ≠ 0 := by linarith
  have : (σ - ρ.re) / ((σ - ρ.re) ^ 2 + 0 ^ 2) = 1 / (σ - ρ.re) := by
    rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero]; field_simp
  rw [this] at h
  exact h

/-- One real zero of a non-principal character, on the real axis. -/
theorem zf_P_real_zero {q : ℕ} [NeZero q] {ψ : DirichletCharacter ℂ q} (hψ : ψ ≠ 1) {σ : ℝ}
    (h1 : 1 < σ) (h2 : σ ≤ 6 / 5) {β : ℝ} (hz : LFunction ψ β = 0) (hb1 : 7 / 10 ≤ β)
    (hb2 : β < 1) : negLogDerivRe ψ σ ≤ -(1 / (σ - β)) + zfK * Real.log (q * 2) := by
  have hβ1 : (β : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h := zf_P_single ψ h1 h2 hβ1 hz (by simpa using hb1) (by simpa using hb2)
  simp only [ofReal_im, ofReal_re, ofReal_zero, zero_mul, add_zero, abs_zero, zero_add, hψ,
    ↓reduceIte, zero_re, zero_sub] at h
  exact h

open Classical in
/-- The real-axis bound: for real non-principal `ψ`, `∑ m'(ρ) Re 1/(σ - ρ) ⩽ 1/(σ - 1) + K₀ + K L`.
-/
theorem zf_real_axis {q : ℕ} [NeZero q] {ψ : DirichletCharacter ℂ q} (hψ : ψ ^ 2 = 1)
    (hψ1 : ψ ≠ 1) {σ : ℝ} (h1 : 1 < σ) (h2 : σ ≤ 6 / 5) (m' : ℂ → ℝ) (hm0 : ∀ ρ, 0 ≤ m' ρ)
    (hm : ∀ ρ, m' ρ ≤ divisor (lzeroFn ψ) (closedBall (11 / 10 : ℂ) (2 / 5)) ρ) :
    ∑ᶠ ρ, m' ρ * (1 / ((σ : ℂ) - ρ)).re ≤ 1 / (σ - 1) + zfK0 + zfK * Real.log (q * 2) := by
  have hp := pair_inequality_one hψ h1
  have hP1 := zf_principal (1 : DirichletCharacter ℂ q) h1 (by linarith)
  have hP2 := zf_l122 ψ h1 h2 0 m' hm0
    (by rw [show ((11 / 10 : ℂ) + ((0 : ℝ) : ℂ) * I) = 11 / 10 by simp]; exact hm)
  simp only [ofReal_zero, zero_mul, add_zero, abs_zero, zero_add, hψ1, ↓reduceIte, zero_re,
    zero_sub] at hP2
  linarith

/-- **The 3–4–1 case.** A zero `ρ` with `1 - β ⩽ 1/(M² L)`, where the poles at `σ + iγ` and
`σ + 2iγ` together contribute at most `M L / 2`, is impossible. -/
theorem zf_case_341 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {ρ : ℂ} (h1 : ρ ≠ 1)
    (hz : LFunction χ ρ = 0) {ℓ σ : ℝ} (hℓ : ℓ = Real.log (q * (|ρ.im| + 2)))
    (hσ : σ = 1 + 1 / (zfM * ℓ)) (hβ : 1 - ρ.re ≤ 1 / (zfM ^ 2 * ℓ))
    (hpole : by classical exact
      4 * (if χ = 1 then 1 / ((σ + ρ.im * I : ℂ) - 1) else 0).re +
        (if χ ^ 2 = 1 then 1 / ((σ + (2 * ρ.im : ℝ) * I : ℂ) - 1) else 0).re ≤ zfM * ℓ / 2) :
    False := by
  classical
  have hℓ2 : 1 / 2 ≤ ℓ := hℓ ▸ zf_log_ge_half q ρ.im
  have hℓ0 : 0 < ℓ := by linarith
  have hM := zfM_ge
  have hK1 := zfK1_nonneg
  have hM10 : 10 ≤ zfM := by linarith
  have hβ1 : ρ.re < 1 := lzeroFn_zero_re_lt_one χ ((lzeroFn_eq_zero_iff χ h1).mpr hz)
  have hnear := zf_beta_near hM10 hℓ2 hβ
  have hδ0 := zf_delta_pos zfM_pos hℓ0
  have hδ5 := zf_delta_le hM10 hℓ2
  have hσ1 : 1 < σ := by rw [hσ]; linarith
  have hσ2 : σ ≤ 6 / 5 := by rw [hσ]; linarith
  have hu := zf_u_bound zfM_pos hℓ0 hβ
  rw [← hσ] at hu
  have h341 := three_four_one χ hσ1 ρ.im
  have hP1 := zf_principal (1 : DirichletCharacter ℂ q) hσ1 (by linarith)
  have hinv : 1 / (σ - 1) = zfM * ℓ := by rw [hσ]; exact zf_inv_delta zfM ℓ
  rw [hinv] at hP1
  have hP2 := zf_P_single χ hσ1 hσ2 h1 hz (by linarith) hβ1
  rw [← hℓ] at hP2
  have hP3 := zf_l122 (χ ^ 2) hσ1 hσ2 (2 * ρ.im) (fun _ => 0) (fun _ => le_refl 0)
    (fun z => zf_divisor_nonneg _ _ _ z)
  simp only [zero_mul, finsum_zero, sub_zero] at hP3
  have hlog := zf_log_two_t q ρ.im
  rw [← hℓ] at hlog
  have hK0 := zfK0_nonneg
  have hK := zfK_pos
  have hKlog := mul_le_mul_of_nonneg_left hlog hK.le
  have hK0ℓ := mul_le_mul_of_nonneg_left hℓ2 hK0
  have key : 4 * (1 / (σ - ρ.re)) ≤ (7 / 2 * zfM + zfK1) * ℓ := by
    unfold zfK1
    nlinarith
  exact zf_num_341 hK1 (by linarith) hℓ0 (by linarith) hu key

theorem zf_pole_val (σ t : ℝ) :
    (1 / ((σ + t * I : ℂ) - 1)).re = (σ - 1) / ((σ - 1) ^ 2 + t ^ 2) := by
  rw [zf_re_one_div]; simp

theorem zf_num_pole_principal {δ γ : ℝ} (hδ : 0 < δ) (hγ : 4 * δ ≤ |γ|) :
    4 * (δ / (δ ^ 2 + γ ^ 2)) + δ / (δ ^ 2 + (2 * γ) ^ 2) ≤ 1 / (2 * δ) := by
  have hg : 16 * δ ^ 2 ≤ γ ^ 2 := by
    rw [← sq_abs γ]; nlinarith
  have h1 : 4 * (δ / (δ ^ 2 + γ ^ 2)) ≤ 1 / (4 * δ) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have h2 : δ / (δ ^ 2 + (2 * γ) ^ 2) ≤ 1 / (4 * δ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have h3 : 1 / (4 * δ) + 1 / (4 * δ) = 1 / (2 * δ) := by field_simp; ring
  linarith

theorem zf_num_pole_real {δ γ : ℝ} (hδ : 0 < δ) (hγ : δ ≤ 2 * |γ|) :
    δ / (δ ^ 2 + (2 * γ) ^ 2) ≤ 1 / (2 * δ) := by
  have hg : δ ^ 2 ≤ (2 * γ) ^ 2 := by
    rw [mul_pow, ← sq_abs γ, ← mul_pow]; exact pow_le_pow_left₀ hδ.le hγ 2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

theorem zf_half_ML {ℓ : ℝ} (hℓ : 0 < ℓ) : zfM * ℓ / 2 = 1 / (2 * (1 / (zfM * ℓ))) := by
  have := zfM_pos; field_simp

/-- **Shape (i).** A zero in the core region belongs to a non-principal character. -/
theorem zf_shape_ne_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {ρ : ℂ} (h1 : ρ ≠ 1)
    (hz : LFunction χ ρ = 0)
    (hβ : 1 - ρ.re ≤ 1 / (zfM ^ 2 * Real.log (q * (|ρ.im| + 2)))) : χ ≠ 1 := by
  classical
  rintro rfl
  have hℓ2 := zf_log_ge_half q ρ.im
  set ℓ := Real.log (q * (|ρ.im| + 2)) with hℓ
  have hℓ0 : 0 < ℓ := by linarith
  have hM10 : 10 ≤ zfM := by linarith [zfM_ge, zfK1_nonneg]
  have hδ0 := zf_delta_pos zfM_pos hℓ0
  by_cases hγ : 4 * (1 / (zfM * ℓ)) ≤ |ρ.im|
  · refine zf_case_341 1 h1 hz hℓ rfl hβ ?_
    rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), ite_eq_left_iff.mpr (fun h => absurd (one_pow 2) h), zf_pole_val, zf_pole_val, add_sub_cancel_left,
      zf_half_ML hℓ0]
    exact zf_num_pole_principal hδ0 hγ
  · have hγ' := not_le.mp hγ
    have hβ1 : ρ.re < 1 := lzeroFn_zero_re_lt_one _ ((lzeroFn_eq_zero_iff _ h1).mpr hz)
    have hnear := zf_beta_near hM10 hℓ2 hβ
    have hζ := zf_principal_zero_zeta h1 (by linarith) hz
    apply zf_zeta_ne_zero h1 _ hζ
    have hn := Complex.norm_le_abs_re_add_abs_im (ρ - 1)
    simp only [sub_re, one_re, sub_im, one_im, sub_zero] at hn
    have hre : |ρ.re - 1| ≤ 2 / zfM := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      refine hβ.trans ?_
      rw [div_le_div_iff₀ (by positivity) zfM_pos]; nlinarith
    have hδ2 : 1 / (zfM * ℓ) ≤ 2 / zfM := by
      rw [div_le_div_iff₀ (by positivity) zfM_pos]; nlinarith [zfM_pos]
    have hR := zfM_R
    have : 10 / zfM = 2 / zfM + 4 * (2 / zfM) := by ring
    linarith

/-- **Shape (ii).** A zero in the core region belongs to a real character. -/
theorem zf_shape_sq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {ρ : ℂ} (h1 : ρ ≠ 1)
    (hz : LFunction χ ρ = 0)
    (hβ : 1 - ρ.re ≤ 1 / (zfM ^ 2 * Real.log (q * (|ρ.im| + 2)))) : χ ^ 2 = 1 := by
  classical
  by_contra hsq
  have hχ1 : χ ≠ 1 := by rintro rfl; exact hsq (one_pow 2)
  have hℓ2 := zf_log_ge_half q ρ.im
  refine zf_case_341 χ h1 hz rfl rfl hβ ?_
  rw [ite_eq_right_iff.mpr (fun h => absurd h hχ1), ite_eq_right_iff.mpr (fun h => absurd h hsq), zero_re]
  have := zfM_pos
  have : 0 ≤ zfM * Real.log (q * (|ρ.im| + 2)) / 2 := by positivity
  linarith

/-- **Shape (iii).** A zero in the core region of a real non-principal character is real. -/
theorem zf_shape_real {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {ρ : ℂ} (h1 : ρ ≠ 1)
    (hz : LFunction χ ρ = 0)
    (hβ : 1 - ρ.re ≤ 1 / (zfM ^ 2 * Real.log (q * (|ρ.im| + 2)))) (hχ1 : χ ≠ 1)
    (hsq : χ ^ 2 = 1) : ρ.im = 0 := by
  classical
  by_contra hγ0
  have hℓ2 := zf_log_ge_half q ρ.im
  set ℓ := Real.log (q * (|ρ.im| + 2)) with hℓ
  have hℓ0 : 0 < ℓ := by linarith
  have hM := zfM_ge
  have hK1 := zfK1_nonneg
  have hM10 : 10 ≤ zfM := by linarith
  have hδ0 := zf_delta_pos zfM_pos hℓ0
  have hδ5 := zf_delta_le hM10 hℓ2
  by_cases hγ : 1 / (zfM * ℓ) ≤ 2 * |ρ.im|
  · refine zf_case_341 χ h1 hz hℓ rfl hβ ?_
    rw [ite_eq_right_iff.mpr (fun h => absurd h hχ1), ite_eq_left_iff.mpr (fun h => absurd hsq h), zero_re, zf_pole_val, add_sub_cancel_left, zf_half_ML hℓ0]
    linarith [zf_num_pole_real hδ0 hγ]
  · have hγ' := not_le.mp hγ
    have hβ1 : ρ.re < 1 := lzeroFn_zero_re_lt_one χ ((lzeroFn_eq_zero_iff χ h1).mpr hz)
    have hnear := zf_beta_near hM10 hℓ2 hβ
    set σ := 1 + 1 / (zfM * ℓ) with hσ
    have hσ1 : 1 < σ := by rw [hσ]; linarith
    have hσ2 : σ ≤ 6 / 5 := by rw [hσ]; linarith
    have hu := zf_u_bound zfM_pos hℓ0 hβ
    rw [← hσ] at hu
    have hz' := zf_conj_zero hsq hχ1 hz
    have hne : ρ ≠ conj ρ := by
      intro h; apply hγ0; have := congrArg Complex.im h; simp at this; linarith
    have hconj1 : conj ρ ≠ 1 := by
      intro h; apply h1; rw [← Complex.conj_conj ρ, h, map_one]
    have him : |ρ.im| ≤ 1 / 10 := by linarith
    have hb1 : ρ ∈ closedBall (11 / 10 : ℂ) (2 / 5) := zf_mem_ball_near (by linarith) hβ1.le him
    have hb2 : conj ρ ∈ closedBall (11 / 10 : ℂ) (2 / 5) :=
      zf_mem_ball_near (by simp; linarith) (by simp; linarith) (by simpa using him)
    have hm : ∀ z, (if z = ρ ∨ z = conj ρ then (1 : ℝ) else 0) ≤
        divisor (lzeroFn χ) (closedBall (11 / 10 : ℂ) (2 / 5)) z := by
      intro z
      split_ifs with h
      · rcases h with rfl | rfl
        · exact_mod_cast zf_divisor_ge χ hb1 (n := 1) (by exact_mod_cast zf_order_ge_one χ h1 hz)
        · exact_mod_cast zf_divisor_ge χ hb2 (n := 1)
            (by exact_mod_cast zf_order_ge_one χ hconj1 hz')
      · exact zf_divisor_nonneg χ _ _ z
    have hra := zf_real_axis hsq hχ1 hσ1 hσ2 _ (fun z => by split_ifs <;> norm_num) hm
    rw [zf_finsum_pair _ hne, zf_re_one_div_real, zf_re_one_div_real] at hra
    simp only [Complex.conj_re, Complex.conj_im, neg_sq] at hra
    have hinv : 1 / (σ - 1) = zfM * ℓ := by rw [hσ]; exact zf_inv_delta zfM ℓ
    rw [hinv] at hra
    have hlog := zf_log_zero_le q ρ.im
    rw [← hℓ] at hlog
    have hK0 := zfK0_nonneg
    have hK := zfK_pos
    have hKlog := mul_le_mul_of_nonneg_left hlog hK.le
    have hK0ℓ := mul_le_mul_of_nonneg_left hℓ2 hK0
    have key : 2 * (σ - ρ.re) / ((σ - ρ.re) ^ 2 + ρ.im ^ 2) ≤ (zfM + zfK1) * ℓ := by
      have : 2 * (σ - ρ.re) / ((σ - ρ.re) ^ 2 + ρ.im ^ 2) =
          (σ - ρ.re) / ((σ - ρ.re) ^ 2 + ρ.im ^ 2) + (σ - ρ.re) / ((σ - ρ.re) ^ 2 + ρ.im ^ 2) :=
        by ring
      rw [this]; unfold zfK1; nlinarith
    have hγ4 : 4 * ρ.im ^ 2 ≤ (1 / (zfM * ℓ)) ^ 2 := by
      have : (2 * |ρ.im|) ^ 2 ≤ (1 / (zfM * ℓ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hγ'.le 2
      rw [mul_pow, sq_abs] at this; linarith
    exact zf_num_conj hK1 hM hℓ0 (zf_delta_mul zfM_pos hℓ0) (by rw [hσ]; linarith) hu hγ4 key

/-- **Shape (iv).** A real zero in the core region of a real non-principal character is simple. -/
theorem zf_shape_simple {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {ρ : ℂ} (h1 : ρ ≠ 1)
    (hz : LFunction χ ρ = 0)
    (hβ : 1 - ρ.re ≤ 1 / (zfM ^ 2 * Real.log (q * (|ρ.im| + 2)))) (hχ1 : χ ≠ 1)
    (hsq : χ ^ 2 = 1) (him : ρ.im = 0) : analyticOrderAt (LFunction χ) ρ = 1 := by
  classical
  rw [← lzeroFn_analyticOrderAt_eq χ h1]
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (zf_order_ne_top χ ρ)
  have hk1 := zf_order_ge_one χ h1 hz
  rw [← hk] at hk1 ⊢
  have hk1' : 1 ≤ k := by exact_mod_cast hk1
  by_contra hk2
  have hk2' : 2 ≤ k := by
    have : k ≠ 1 := fun h => hk2 (by rw [h]; rfl)
    omega
  have hℓ2 := zf_log_ge_half q ρ.im
  set ℓ := Real.log (q * (|ρ.im| + 2)) with hℓ
  have hℓ0 : 0 < ℓ := by linarith
  have hM := zfM_ge
  have hK1 := zfK1_nonneg
  have hM10 : 10 ≤ zfM := by linarith
  have hδ5 := zf_delta_le hM10 hℓ2
  have hβ1 : ρ.re < 1 := lzeroFn_zero_re_lt_one χ ((lzeroFn_eq_zero_iff χ h1).mpr hz)
  have hnear := zf_beta_near hM10 hℓ2 hβ
  set σ := 1 + 1 / (zfM * ℓ) with hσ
  have hσ1 : 1 < σ := by rw [hσ]; linarith [zf_delta_pos zfM_pos hℓ0]
  have hσ2 : σ ≤ 6 / 5 := by rw [hσ]; linarith
  have hu := zf_u_bound zfM_pos hℓ0 hβ
  rw [← hσ] at hu
  have hb : ρ ∈ closedBall (11 / 10 : ℂ) (2 / 5) :=
    zf_mem_ball_near (by linarith) hβ1.le (by rw [him]; norm_num)
  have hm : ∀ z, (if z = ρ then (2 : ℝ) else 0) ≤
      divisor (lzeroFn χ) (closedBall (11 / 10 : ℂ) (2 / 5)) z := by
    intro z
    split_ifs with h
    · subst h
      exact_mod_cast zf_divisor_ge χ hb (n := 2) (by rw [← hk]; exact_mod_cast hk2')
    · exact zf_divisor_nonneg χ _ _ z
  have hra := zf_real_axis hsq hχ1 hσ1 hσ2 _ (fun z => by split_ifs <;> norm_num) hm
  simp only [zf_finsum_single] at hra
  rw [zf_re_one_div_real, him] at hra
  have hne : σ - ρ.re ≠ 0 := by linarith
  have h2 : (σ - ρ.re) / ((σ - ρ.re) ^ 2 + 0 ^ 2) = 1 / (σ - ρ.re) := by
    rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero]; field_simp
  rw [h2] at hra
  have hinv : 1 / (σ - 1) = zfM * ℓ := by rw [hσ]; exact zf_inv_delta zfM ℓ
  rw [hinv] at hra
  have hlog := zf_log_zero_le q ρ.im
  rw [← hℓ] at hlog
  have hK0 := zfK0_nonneg
  have hK := zfK_pos
  have hKlog := mul_le_mul_of_nonneg_left hlog hK.le
  have hK0ℓ := mul_le_mul_of_nonneg_left hℓ2 hK0
  have key : 1 / (σ - ρ.re) + 1 / (σ - ρ.re) ≤ (zfM + zfK1) * ℓ := by unfold zfK1; nlinarith
  exact zf_num_pair hK1 (by linarith) hℓ0 (by linarith) hu (by linarith) hu key

/-- The shape of a zero in the core region `1 - β ⩽ 1/(M² log(q(|γ| + 2)))`. -/
theorem zf_core_shape {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {ρ : ℂ} (h1 : ρ ≠ 1)
    (hz : LFunction χ ρ = 0)
    (hβ : 1 - ρ.re ≤ 1 / (zfM ^ 2 * Real.log (q * (|ρ.im| + 2)))) :
    χ ≠ 1 ∧ χ ^ 2 = 1 ∧ ρ.im = 0 ∧ analyticOrderAt (LFunction χ) ρ = 1 := by
  have a := zf_shape_ne_one χ h1 hz hβ
  have b := zf_shape_sq χ h1 hz hβ
  have c := zf_shape_real χ h1 hz hβ a b
  exact ⟨a, b, c, zf_shape_simple χ h1 hz hβ a b c⟩

theorem zf_beta_lt_one {q : ℕ} [NeZero q] {ψ : DirichletCharacter ℂ q} (hψ : ψ ≠ 1) {β : ℝ}
    (hz : LFunction ψ β = 0) : β < 1 := by
  by_contra h
  exact LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (by simpa using not_lt.mp h) hz

/-- **The pair case.** Real zeros of two real non-principal characters mod `Q` with a
non-principal product cannot both be in the core region. -/
theorem zf_case_pair {Q : ℕ} [NeZero Q] {ψ₁ ψ₂ : DirichletCharacter ℂ Q} (h₁ : ψ₁ ^ 2 = 1)
    (h₂ : ψ₂ ^ 2 = 1) (hn₁ : ψ₁ ≠ 1) (hn₂ : ψ₂ ≠ 1) (h₁₂ : ψ₁ * ψ₂ ≠ 1) {β₁ β₂ : ℝ}
    (hz₁ : LFunction ψ₁ β₁ = 0) (hz₂ : LFunction ψ₂ β₂ = 0)
    (hb₁ : 1 - β₁ ≤ 1 / (zfM ^ 2 * Real.log (Q * 2)))
    (hb₂ : 1 - β₂ ≤ 1 / (zfM ^ 2 * Real.log (Q * 2))) : False := by
  have hℓ2 := zf_log_two_ge_half Q
  set ℓ := Real.log (Q * 2) with hℓ
  have hℓ0 : 0 < ℓ := by linarith
  have hM := zfM_ge
  have hK1 := zfK1_nonneg
  have hM10 : 10 ≤ zfM := by linarith
  have hδ5 := zf_delta_le hM10 hℓ2
  have hlt₁ := zf_beta_lt_one hn₁ hz₁
  have hlt₂ := zf_beta_lt_one hn₂ hz₂
  have hnear₁ := zf_beta_near hM10 hℓ2 hb₁
  have hnear₂ := zf_beta_near hM10 hℓ2 hb₂
  set σ := 1 + 1 / (zfM * ℓ) with hσ
  have hσ1 : 1 < σ := by rw [hσ]; linarith [zf_delta_pos zfM_pos hℓ0]
  have hσ2 : σ ≤ 6 / 5 := by rw [hσ]; linarith
  have hu₁ := zf_u_bound zfM_pos hℓ0 hb₁
  have hu₂ := zf_u_bound zfM_pos hℓ0 hb₂
  rw [← hσ] at hu₁ hu₂
  have hp := pair_inequality h₁ h₂ hσ1
  have hP1 := zf_principal (1 : DirichletCharacter ℂ Q) hσ1 (by linarith)
  have hinv : 1 / (σ - 1) = zfM * ℓ := by rw [hσ]; exact zf_inv_delta zfM ℓ
  rw [hinv] at hP1
  have hP₁ := zf_P_real_zero hn₁ hσ1 hσ2 hz₁ (by linarith) hlt₁
  have hP₂ := zf_P_real_zero hn₂ hσ1 hσ2 hz₂ (by linarith) hlt₂
  have hP₁₂ := zf_P_none h₁₂ hσ1 hσ2 0
  simp only [ofReal_zero, zero_mul, add_zero, abs_zero, zero_add] at hP₁₂
  rw [← hℓ] at hP₁ hP₂ hP₁₂
  have hK0 := zfK0_nonneg
  have hK := zfK_pos
  have hK0ℓ := mul_le_mul_of_nonneg_left hℓ2 hK0
  have key : 1 / (σ - β₁) + 1 / (σ - β₂) ≤ (zfM + zfK1) * ℓ := by unfold zfK1; nlinarith
  exact zf_num_pair hK1 (by linarith) hℓ0 (by linarith) hu₁ (by linarith) hu₂ key

/-- Two distinct real zeros of one real non-principal character cannot both be in the core
region. -/
theorem zf_case_two_real {q : ℕ} [NeZero q] {ψ : DirichletCharacter ℂ q} (hsq : ψ ^ 2 = 1)
    (hn : ψ ≠ 1) {β₁ β₂ : ℝ} (hne : β₁ ≠ β₂) (hz₁ : LFunction ψ β₁ = 0)
    (hz₂ : LFunction ψ β₂ = 0) (hb₁ : 1 - β₁ ≤ 1 / (zfM ^ 2 * Real.log (q * 2)))
    (hb₂ : 1 - β₂ ≤ 1 / (zfM ^ 2 * Real.log (q * 2))) : False := by
  have hℓ2 := zf_log_two_ge_half q
  set ℓ := Real.log (q * 2) with hℓ
  have hℓ0 : 0 < ℓ := by linarith
  have hM := zfM_ge
  have hK1 := zfK1_nonneg
  have hM10 : 10 ≤ zfM := by linarith
  have hδ5 := zf_delta_le hM10 hℓ2
  have hlt₁ := zf_beta_lt_one hn hz₁
  have hlt₂ := zf_beta_lt_one hn hz₂
  have hnear₁ := zf_beta_near hM10 hℓ2 hb₁
  have hnear₂ := zf_beta_near hM10 hℓ2 hb₂
  set σ := 1 + 1 / (zfM * ℓ) with hσ
  have hσ1 : 1 < σ := by rw [hσ]; linarith [zf_delta_pos zfM_pos hℓ0]
  have hσ2 : σ ≤ 6 / 5 := by rw [hσ]; linarith
  have hu₁ := zf_u_bound zfM_pos hℓ0 hb₁
  have hu₂ := zf_u_bound zfM_pos hℓ0 hb₂
  rw [← hσ] at hu₁ hu₂
  have hne' : (β₁ : ℂ) ≠ β₂ := fun h => hne (Complex.ofReal_injective h)
  have hβ1₁ : (β₁ : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hβ1₂ : (β₂ : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hb₁' : (β₁ : ℂ) ∈ closedBall (11 / 10 : ℂ) (2 / 5) :=
    zf_mem_ball_near (by simp; linarith) (by simp; linarith) (by simp)
  have hb₂' : (β₂ : ℂ) ∈ closedBall (11 / 10 : ℂ) (2 / 5) :=
    zf_mem_ball_near (by simp; linarith) (by simp; linarith) (by simp)
  have hm : ∀ z, (if z = (β₁ : ℂ) ∨ z = (β₂ : ℂ) then (1 : ℝ) else 0) ≤
      divisor (lzeroFn ψ) (closedBall (11 / 10 : ℂ) (2 / 5)) z := by
    intro z
    split_ifs with h
    · rcases h with rfl | rfl
      · exact_mod_cast zf_divisor_ge ψ hb₁' (n := 1) (by exact_mod_cast zf_order_ge_one ψ hβ1₁ hz₁)
      · exact_mod_cast zf_divisor_ge ψ hb₂' (n := 1) (by exact_mod_cast zf_order_ge_one ψ hβ1₂ hz₂)
    · exact zf_divisor_nonneg ψ _ _ z
  have hra := zf_real_axis hsq hn hσ1 hσ2 _ (fun z => by split_ifs <;> norm_num) hm
  rw [zf_finsum_pair _ hne', zf_re_one_div_ofReal, zf_re_one_div_ofReal] at hra
  have hinv : 1 / (σ - 1) = zfM * ℓ := by rw [hσ]; exact zf_inv_delta zfM ℓ
  rw [hinv, ← hℓ] at hra
  have hK0 := zfK0_nonneg
  have hK := zfK_pos
  have hK0ℓ := mul_le_mul_of_nonneg_left hℓ2 hK0
  have key : 1 / (σ - β₁) + 1 / (σ - β₂) ≤ (zfM + zfK1) * ℓ := by unfold zfK1; nlinarith
  exact zf_num_pair hK1 (by linarith) hℓ0 (by linarith) hu₁ (by linarith) hu₂ key

theorem zf_real_inv_self {q : ℕ} {χ : DirichletCharacter ℂ q} (h : χ ^ 2 = 1) : χ⁻¹ = χ :=
  inv_eq_of_mul_eq_one_right (by rw [← sq]; exact h)

/-- Uniqueness in the core region: two real zeros near `1` are the same zero of the same
character. -/
theorem zf_core_unique {q : ℕ} [NeZero q] {χ₁ χ₂ : DirichletCharacter ℂ q} {β₁ β₂ : ℝ}
    (h1₁ : (β₁ : ℂ) ≠ 1) (h1₂ : (β₂ : ℂ) ≠ 1) (hz₁ : LFunction χ₁ β₁ = 0)
    (hz₂ : LFunction χ₂ β₂ = 0) (hb₁ : 1 - β₁ ≤ 1 / (zfM ^ 2 * Real.log (q * 2)))
    (hb₂ : 1 - β₂ ≤ 1 / (zfM ^ 2 * Real.log (q * 2))) : χ₁ = χ₂ ∧ β₁ = β₂ := by
  have hβ' : ∀ β : ℝ, 1 - β ≤ 1 / (zfM ^ 2 * Real.log (q * 2)) →
      1 - (β : ℂ).re ≤ 1 / (zfM ^ 2 * Real.log (q * (|(β : ℂ).im| + 2))) := by
    intro β h; simpa using h
  have hn₁ := zf_shape_ne_one χ₁ h1₁ hz₁ (hβ' _ hb₁)
  have hn₂ := zf_shape_ne_one χ₂ h1₂ hz₂ (hβ' _ hb₂)
  have hsq₁ := zf_shape_sq χ₁ h1₁ hz₁ (hβ' _ hb₁)
  have hsq₂ := zf_shape_sq χ₂ h1₂ hz₂ (hβ' _ hb₂)
  by_cases hχ : χ₁ = χ₂
  · refine ⟨hχ, ?_⟩
    subst hχ
    by_contra hne
    exact zf_case_two_real hsq₁ hn₁ hne hz₁ hz₂ hb₁ hb₂
  · exfalso
    refine zf_case_pair hsq₁ hsq₂ hn₁ hn₂ ?_ hz₁ hz₂ hb₁ hb₂
    intro h
    apply hχ
    rw [← zf_real_inv_self hsq₁]
    exact inv_eq_of_mul_eq_one_right h

/-! ### WS2: the principal character and `ζ` -/

/-- **The zero-free region for `ζ`.** There is an absolute `c > 0` with `ζ(β + iγ) ≠ 0` for
`β ⩾ 1 - c / log(|γ| + 2)`, `β + iγ ≠ 1`. Large `|γ|`: the 3–4–1 inequality and `lemma12_2`;
small `|γ|`: the pole of `ζ` at `1` (`zeta_punctured_disc`, whose radius is not explicit). -/
theorem zeta_zeroFreeRegion : ∃ c : ℝ, 0 < c ∧ ∀ β γ : ℝ, riemannZeta (β + γ * I) = 0 →
    (β + γ * I : ℂ) ≠ 1 → β < 1 - c / Real.log (|γ| + 2) := by
  refine ⟨1 / zfM ^ 2, by have := zfM_pos; positivity, fun β γ hz h1 => ?_⟩
  by_contra hc
  have hc' := not_lt.mp hc
  refine zf_shape_ne_one (q := 1) (1 : DirichletCharacter ℂ 1) (ρ := β + γ * I) h1
    (by rw [LFunction_modOne_eq]; exact hz) ?_ rfl
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add, Nat.cast_one, one_mul]
  rw [div_div] at hc'
  linarith

/-- `c₁ = 1/(2M²)`, the constant of the region `ℛ_q`. -/
noncomputable def zfC1 : ℝ := 1 / (2 * zfM ^ 2)

theorem zfC1_pos : 0 < zfC1 := by unfold zfC1; have := zfM_pos; positivity

theorem zfC1_le : zfC1 ≤ 1 / 200 := by
  unfold zfC1
  have hM : 10 ≤ zfM := by linarith [zfM_ge, zfK1_nonneg]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith

/-- `ρ` is a zero of `L(s, χ)` in the region `ℛ_q`: `ρ ≠ 1` and
`Re ρ ⩾ 1 - c / log(q max{1, |Im ρ|})`. -/
def InZeroRegion (c : ℝ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (ρ : ℂ) : Prop :=
  ρ ≠ 1 ∧ 1 - c / Real.log (q * max 1 |ρ.im|) ≤ ρ.re ∧ LFunction χ ρ = 0

/-- The region `ℛ_q` lies inside the core region, for `q ⩾ 3`. -/
theorem zf_region_le_core {q : ℕ} (hq : 3 ≤ q) (t : ℝ) :
    zfC1 / Real.log (q * max 1 |t|) ≤ 1 / (zfM ^ 2 * Real.log (q * (|t| + 2))) := by
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hm1 : (1 : ℝ) ≤ max 1 |t| := le_max_left _ _
  have hmt : |t| ≤ max 1 |t| := le_max_right _ _
  have hA : 0 < Real.log (q * max 1 |t|) := Real.log_pos (by nlinarith)
  have hB0 : 0 < Real.log (q * (|t| + 2)) := Real.log_pos (by nlinarith [abs_nonneg t])
  have hB : Real.log (q * (|t| + 2)) ≤ 2 * Real.log (q * max 1 |t|) := by
    rw [← Real.log_rpow (by positivity) 2]
    apply Real.log_le_log (by positivity)
    rw [Real.rpow_two]
    have h1 : (q : ℝ) * (|t| + 2) ≤ q * (3 * max 1 |t|) := by nlinarith
    have hqm : (3 : ℝ) ≤ q * max 1 |t| := by nlinarith
    have h2 : (q : ℝ) * (3 * max 1 |t|) ≤ (q * max 1 |t|) ^ 2 := by
      have : (q * max 1 |t|) ^ 2 - q * (3 * max 1 |t|) = (q * max 1 |t|) * (q * max 1 |t| - 3) :=
        by ring
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ q * max 1 |t|) (by linarith : (0 : ℝ) ≤ q * max 1 |t| - 3)]
    linarith
  unfold zfC1
  have hM := zfM_pos
  rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hB (sq_nonneg zfM)]

theorem zf_region_core {q : ℕ} [NeZero q] (hq : 3 ≤ q) {χ : DirichletCharacter ℂ q} {ρ : ℂ}
    (h : InZeroRegion zfC1 χ ρ) :
    1 - ρ.re ≤ 1 / (zfM ^ 2 * Real.log (q * (|ρ.im| + 2))) := by
  have := zf_region_le_core hq ρ.im
  linarith [h.2.1]

/-- **The principal character.** For `q ⩾ 3`, no zero `ρ ≠ 1` of `L(s, χ₀)` lies in `ℛ_q`. -/
theorem principal_zeroFreeRegion : ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q], 3 ≤ q →
    ∀ ρ : ℂ, ρ ≠ 1 → LFunction (1 : DirichletCharacter ℂ q) ρ = 0 →
      ρ.re < 1 - c / Real.log (q * max 1 |ρ.im|) := by
  refine ⟨zfC1, zfC1_pos, fun q _ hq ρ h1 hz => ?_⟩
  by_contra hc
  have hR : InZeroRegion zfC1 (1 : DirichletCharacter ℂ q) ρ := ⟨h1, not_lt.mp hc, hz⟩
  exact zf_shape_ne_one _ h1 hz (zf_region_core hq hR) rfl

/-! ### WS3: Z1, Theorem 12.3 -/

theorem zf_region_shape {q : ℕ} [NeZero q] (hq : 3 ≤ q) {χ : DirichletCharacter ℂ q} {ρ : ℂ}
    (h : InZeroRegion zfC1 χ ρ) :
    χ ≠ 1 ∧ χ ^ 2 = 1 ∧ ρ.im = 0 ∧ analyticOrderAt (LFunction χ) ρ = 1 :=
  zf_core_shape χ h.1 h.2.2 (zf_region_core hq h)

theorem zf_eq_ofReal_re {ρ : ℂ} (h : ρ.im = 0) : ρ = (ρ.re : ℂ) :=
  Complex.ext (by simp) (by simp [h])

theorem zf_region_unique {q : ℕ} [NeZero q] (hq : 3 ≤ q) {χ χ' : DirichletCharacter ℂ q}
    {ρ ρ' : ℂ} (h : InZeroRegion zfC1 χ ρ) (h' : InZeroRegion zfC1 χ' ρ') :
    χ = χ' ∧ ρ = ρ' := by
  have him := (zf_region_shape hq h).2.2.1
  have him' := (zf_region_shape hq h').2.2.1
  have hρ := zf_eq_ofReal_re him
  have hρ' := zf_eq_ofReal_re him'
  have hb := zf_region_core hq h
  have hb' := zf_region_core hq h'
  rw [him, abs_zero, zero_add] at hb
  rw [him', abs_zero, zero_add] at hb'
  have hz : LFunction χ (ρ.re : ℂ) = 0 := by rw [← hρ]; exact h.2.2
  have hz' : LFunction χ' (ρ'.re : ℂ) = 0 := by rw [← hρ']; exact h'.2.2
  have h1 : (ρ.re : ℂ) ≠ 1 := by rw [← hρ]; exact h.1
  have h1' : (ρ'.re : ℂ) ≠ 1 := by rw [← hρ']; exact h'.1
  obtain ⟨hχ, hβ⟩ := zf_core_unique h1 h1' hz hz' hb hb'
  exact ⟨hχ, by rw [hρ, hρ', hβ]⟩

/-- **Theorem 12.3 (Z1).** There is an absolute `c₁ > 0` such that, for every `q ⩾ 3`:
every zero `(χ, ρ)` in `ℛ_q` (with `ρ ≠ 1`) has `χ` real and non-principal and `ρ` real and
simple; and any two zeros in `ℛ_q`, over all characters mod `q`, are the same zero of the same
character. Unconditional. -/
theorem theorem12_3 : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (q : ℕ) [NeZero q], 3 ≤ q →
    (∀ (χ : DirichletCharacter ℂ q) (ρ : ℂ), InZeroRegion c₁ χ ρ →
      χ ≠ 1 ∧ χ ^ 2 = 1 ∧ ρ.im = 0 ∧ analyticOrderAt (LFunction χ) ρ = 1) ∧
    (∀ (χ χ' : DirichletCharacter ℂ q) (ρ ρ' : ℂ), InZeroRegion c₁ χ ρ →
      InZeroRegion c₁ χ' ρ' → χ = χ' ∧ ρ = ρ') :=
  ⟨zfC1, zfC1_pos, fun _ _ hq =>
    ⟨fun _ _ h => zf_region_shape hq h, fun _ _ _ _ h h' => zf_region_unique hq h h'⟩⟩

/-- The data of a possible exceptional zero mod `q`: a real non-principal `χ₁` and a real
simple zero `β₁ ∈ (0, 1)` with `β₁ ⩾ 1 - c / log q`. -/
structure ExceptionalData (c : ℝ) (q : ℕ) [NeZero q] where
  χ : DirichletCharacter ℂ q
  β : ℝ
  sq_eq_one : χ ^ 2 = 1
  ne_one : χ ≠ 1
  pos : 0 < β
  lt_one : β < 1
  isZero : LFunction χ β = 0
  simple : analyticOrderAt (LFunction χ) β = 1
  near : 1 - c / Real.log q ≤ β

/-- **Z1, packaged.** For each `q ⩾ 3` there is an `Option (ExceptionalData c₁ q)` such that every
zero `ρ ≠ 1` of every `L(s, χ)` mod `q` either has `Re ρ < 1 - c₁ / log(q max{1, |Im ρ|})` or is the
recorded exceptional zero. The exceptional zero is not excluded. -/
theorem exceptionalZero_option : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (q : ℕ) [NeZero q], 3 ≤ q →
    ∃ E : Option (ExceptionalData c₁ q), ∀ (χ : DirichletCharacter ℂ q) (ρ : ℂ), ρ ≠ 1 →
      LFunction χ ρ = 0 →
        ρ.re < 1 - c₁ / Real.log (q * max 1 |ρ.im|) ∨ ∃ e ∈ E, χ = e.χ ∧ ρ = e.β := by
  refine ⟨zfC1, zfC1_pos, fun q _ hq => ?_⟩
  by_cases hex : ∃ (χ : DirichletCharacter ℂ q) (ρ : ℂ), InZeroRegion zfC1 χ ρ
  · obtain ⟨χ, ρ, hR⟩ := hex
    obtain ⟨hn, hsq, him, hsimp⟩ := zf_region_shape hq hR
    have hρ := zf_eq_ofReal_re him
    have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
    have hlogq : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) (by linarith)
    have hlog2 := Real.log_two_gt_d9
    have hnear : 1 - zfC1 / Real.log q ≤ ρ.re := by
      have := hR.2.1
      rwa [him, abs_zero, max_eq_left zero_le_one, mul_one] at this
    have hsmall : zfC1 / Real.log q < 1 := by
      rw [div_lt_one (by linarith)]; linarith [zfC1_le]
    have hz : LFunction χ (ρ.re : ℂ) = 0 := by rw [← hρ]; exact hR.2.2
    have hs : analyticOrderAt (LFunction χ) (ρ.re : ℂ) = 1 := by rw [← hρ]; exact hsimp
    have hlt : ρ.re < 1 := lzeroFn_zero_re_lt_one χ ((lzeroFn_eq_zero_iff χ hR.1).mpr hR.2.2)
    refine ⟨some ⟨χ, ρ.re, hsq, hn, by linarith, hlt, hz, hs, hnear⟩, fun χ' ρ' h1 hz' => ?_⟩
    by_cases hR' : InZeroRegion zfC1 χ' ρ'
    · obtain ⟨hχ, hρρ⟩ := zf_region_unique hq hR' hR
      exact Or.inr ⟨_, rfl, hχ, by rw [hρρ]; exact hρ⟩
    · left
      by_contra hc
      exact hR' ⟨h1, not_lt.mp hc, hz'⟩
  · refine ⟨none, fun χ ρ h1 hz => Or.inl ?_⟩
    by_contra hc
    exact hex ⟨χ, ρ, h1, not_lt.mp hc, hz⟩

/-! ### WS4: Landau's Theorem 12.5 and Page's Corollary 12.7 -/

theorem zf_log_double_le {X : ℝ} (hX : 2 ≤ X) : Real.log (X * 2) ≤ 2 * Real.log X := by
  rw [← Real.log_rpow (by linarith) 2]
  apply Real.log_le_log (by positivity)
  rw [Real.rpow_two]; nlinarith

theorem zf_c1_le {X : ℝ} (hX : 2 ≤ X) :
    zfC1 / Real.log X ≤ 1 / (zfM ^ 2 * Real.log (X * 2)) := by
  have hA : 0 < Real.log X := Real.log_pos (by linarith)
  have hB : 0 < Real.log (X * 2) := Real.log_pos (by linarith)
  have hM := zfM_pos
  unfold zfC1
  rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (zf_log_double_le hX) (sq_nonneg zfM)]

theorem zf_level_ge_two {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (h : χ ≠ 1) : 2 ≤ q := by
  by_contra hq
  have h0 := NeZero.ne q
  exact h (DirichletCharacter.level_one' χ (by omega))

/-- Landau's theorem with the explicit constant `c₁`. -/
theorem zf_landau {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] {χ₁ : DirichletCharacter ℂ q₁}
    {χ₂ : DirichletCharacter ℂ q₂} (h₁ : χ₁ ^ 2 = 1) (h₂ : χ₂ ^ 2 = 1) (hn₁ : χ₁ ≠ 1)
    (hn₂ : χ₂ ≠ 1)
    (h₁₂ : changeLevel (dvd_mul_right q₁ q₂) χ₁ * changeLevel (dvd_mul_left q₂ q₁) χ₂ ≠ 1)
    {β₁ β₂ : ℝ} (hz₁ : LFunction χ₁ β₁ = 0) (hz₂ : LFunction χ₂ β₂ = 0) :
    min β₁ β₂ ≤ 1 - zfC1 / Real.log (q₁ * q₂) := by
  by_contra hc
  have hc' := not_le.mp hc
  have hb₁ := lt_of_lt_of_le hc' (min_le_left _ _)
  have hb₂ := lt_of_lt_of_le hc' (min_le_right _ _)
  have hq₁ : (2 : ℝ) ≤ q₁ := by exact_mod_cast zf_level_ge_two hn₁
  have hq₂ : (2 : ℝ) ≤ q₂ := by exact_mod_cast zf_level_ge_two hn₂
  have hQ : (2 : ℝ) ≤ q₁ * q₂ := by nlinarith
  have hc1 := zf_c1_le hQ
  have hb₁' : 1 - β₁ ≤ 1 / (zfM ^ 2 * Real.log (((q₁ * q₂ : ℕ) : ℝ) * 2)) := by
    push_cast; linarith
  have hb₂' : 1 - β₂ ≤ 1 / (zfM ^ 2 * Real.log (((q₁ * q₂ : ℕ) : ℝ) * 2)) := by
    push_cast; linarith
  refine zf_case_pair (ψ₁ := changeLevel (dvd_mul_right q₁ q₂) χ₁)
    (ψ₂ := changeLevel (dvd_mul_left q₂ q₁) χ₂) (by rw [← map_pow, h₁, map_one])
    (by rw [← map_pow, h₂, map_one]) (fun h => hn₁ ((changeLevel_eq_one_iff _).mp h))
    (fun h => hn₂ ((changeLevel_eq_one_iff _).mp h)) h₁₂ ?_ ?_ hb₁' hb₂'
  · rw [LFunction_changeLevel _ χ₁ (Or.inl hn₁), hz₁, zero_mul]
  · rw [LFunction_changeLevel _ χ₂ (Or.inl hn₂), hz₂, zero_mul]

/-- **Landau's Theorem 12.5 (Z2).** There is an absolute `c > 0` such that for real non-principal
`χ₁` mod `q₁` and `χ₂` mod `q₂` whose lifts to modulus `q₁q₂` have non-principal product (the form
used here of "not induced by the same primitive character"), and real zeros `β₁, β₂` of their
`L`-functions, `min{β₁, β₂} ⩽ 1 - c / log(q₁q₂)`. Unconditional. -/
theorem landau_theorem12_5 : ∃ c : ℝ, 0 < c ∧ ∀ (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂), χ₁ ^ 2 = 1 → χ₂ ^ 2 = 1 →
    χ₁ ≠ 1 → χ₂ ≠ 1 →
    changeLevel (dvd_mul_right q₁ q₂) χ₁ * changeLevel (dvd_mul_left q₂ q₁) χ₂ ≠ 1 →
    ∀ β₁ β₂ : ℝ, LFunction χ₁ β₁ = 0 → LFunction χ₂ β₂ = 0 →
      min β₁ β₂ ≤ 1 - c / Real.log (q₁ * q₂) :=
  ⟨zfC1, zfC1_pos, fun _ _ _ _ _ _ h₁ h₂ hn₁ hn₂ h₁₂ _ _ hz₁ hz₂ =>
    zf_landau h₁ h₂ hn₁ hn₂ h₁₂ hz₁ hz₂⟩

theorem zf_log_mul_le {a b Q : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (haQ : a ≤ Q) (hbQ : b ≤ Q) :
    Real.log (a * b) ≤ 2 * Real.log Q := by
  rw [← Real.log_rpow (by linarith) 2]
  apply Real.log_le_log (by positivity)
  rw [Real.rpow_two]; nlinarith

/-- **Page's Corollary 12.7 (Z3).** There is an absolute `c > 0` such that, for `Q ⩾ 3`, two real
primitive characters of conductors at most `Q`, each of whose `L`-functions has a real zero
`β < 1` with `β > 1 - c / log Q`, are the same character: their moduli are equal, and they are
equal after transport along that equality (`HEq`). Unconditional. -/
theorem page_corollary12_7 : ∃ c : ℝ, 0 < c ∧ ∀ Q : ℕ, 3 ≤ Q → ∀ (q₁ q₂ : ℕ) [NeZero q₁]
    [NeZero q₂] (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂),
    χ₁.IsPrimitive → χ₂.IsPrimitive → χ₁ ^ 2 = 1 → χ₂ ^ 2 = 1 → q₁ ≤ Q → q₂ ≤ Q →
    ∀ β₁ β₂ : ℝ, β₁ < 1 → β₂ < 1 → LFunction χ₁ β₁ = 0 → LFunction χ₂ β₂ = 0 →
      1 - c / Real.log Q < β₁ → 1 - c / Real.log Q < β₂ → q₁ = q₂ ∧ HEq χ₁ χ₂ := by
  refine ⟨zfC1 / 2, by have := zfC1_pos; positivity, ?_⟩
  intro Q hQ q₁ q₂ _ _ χ₁ χ₂ hp₁ hp₂ h₁ h₂ hq₁ hq₂ β₁ β₂ hl₁ hl₂ hz₁ hz₂ hb₁ hb₂
  have hQ' : (3 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hlogQ : 0 < Real.log Q := Real.log_pos (by linarith)
  have hq₁' : (1 : ℝ) ≤ q₁ := zf_q_ge_one q₁
  have hq₂' : (1 : ℝ) ≤ q₂ := zf_q_ge_one q₂
  have hq₁Q : (q₁ : ℝ) ≤ Q := by exact_mod_cast hq₁
  have hq₂Q : (q₂ : ℝ) ≤ Q := by exact_mod_cast hq₂
  have hc1 := zfC1_pos
  -- `c / log Q ⩽ 1 / (M² log(2 q))`, so each character is non-principal
  have hcore : ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Q →
      zfC1 / 2 / Real.log Q ≤ 1 / (zfM ^ 2 * Real.log (q * 2)) := by
    intro q _ hqQ
    have hq1 := zf_q_ge_one q
    have h2Q : Real.log (q * 2) ≤ 2 * Real.log Q :=
      zf_log_mul_le hq1 (by norm_num) hqQ (by linarith)
    have hlq : 0 < Real.log (q * 2) := Real.log_pos (by linarith)
    have hM := zfM_pos
    unfold zfC1
    rw [div_div, div_div, one_div_le_one_div (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2Q (sq_nonneg zfM)]
  have hne : ∀ β : ℝ, β < 1 → (β : ℂ) ≠ 1 := by
    intro β hβ h; have := congrArg Complex.re h; simp at this; linarith
  have hn₁ : χ₁ ≠ 1 := zf_shape_ne_one χ₁ (hne β₁ hl₁) hz₁
    (by simp only [ofReal_re, ofReal_im, abs_zero, zero_add]; linarith [hcore q₁ hq₁Q])
  have hn₂ : χ₂ ≠ 1 := zf_shape_ne_one χ₂ (hne β₂ hl₂) hz₂
    (by simp only [ofReal_re, ofReal_im, abs_zero, zero_add]; linarith [hcore q₂ hq₂Q])
  -- the lifts have principal product, by Landau
  have hprod : changeLevel (dvd_mul_right q₁ q₂) χ₁ * changeLevel (dvd_mul_left q₂ q₁) χ₂ = 1 := by
    by_contra h₁₂
    have hL := zf_landau h₁ h₂ hn₁ hn₂ h₁₂ hz₁ hz₂
    have hlog12 := zf_log_mul_le hq₁' hq₂' hq₁Q hq₂Q
    have hl12 : 0 < Real.log (q₁ * q₂) := Real.log_pos (by
      have := zf_level_ge_two hn₁; have : (2 : ℝ) ≤ q₁ := by exact_mod_cast this
      nlinarith)
    have hcmp : zfC1 / 2 / Real.log Q ≤ zfC1 / Real.log (q₁ * q₂) := by
      rw [div_div, div_le_div_iff₀ (by positivity) hl12]; nlinarith
    have := min_le_iff.mp hL
    rcases this with h | h <;> linarith
  -- so the lifts are equal, hence so are the conductors and the characters
  have hψ : changeLevel (dvd_mul_right q₁ q₂) χ₁ = changeLevel (dvd_mul_left q₂ q₁) χ₂ := by
    have hr : (changeLevel (dvd_mul_right q₁ q₂) χ₁) ^ 2 = 1 := by rw [← map_pow, h₁, map_one]
    rw [← zf_real_inv_self hr]
    exact inv_eq_of_mul_eq_one_right hprod
  have hcond := congrArg DirichletCharacter.conductor hψ
  rw [conductor_changeLevel, conductor_changeLevel, (isPrimitive_def χ₁).mp hp₁,
    (isPrimitive_def χ₂).mp hp₂] at hcond
  subst hcond
  exact ⟨rfl, heq_of_eq (changeLevel_injective _ hψ)⟩

end PsiQ2
