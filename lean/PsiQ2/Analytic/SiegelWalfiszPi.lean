import PsiQ2.Analytic.Siegel
import PsiQ2.SophieGermain.LowerBound.MoebiusProgressions
import PsiQ2.SophieGermain.LowerBound.LinearSieveProof

/-!
# Siegel–Walfisz, part 7 (Stage A): from `ψ` to `π`, and `siegelWalfisz_obligation` proved (Brief 90)

The reduction of §47.0 of `docs/sg_character_large_sieve.md`:

* WS1, `ψ` to `θ`: `psiAP N q a − thetaAP N q a ∈ [0, ψ(N) − θ(N)]` and mathlib's
  `Chebyshev.psi_sub_theta_le`; with Brief 89's `siegelWalfisz_psi`, the Siegel–Walfisz theorem
  for `θ` (`siegelWalfisz_theta`).
* WS2, `θ` to `π`: the inverted Abel identity (`primeCountAP_eq_inv_abel`), the main term against
  `li` to `O(1)` (`liMain_sub_logIntegral_bounds`), and the error transform with a per-term bound
  uniform in `q` (`primeCountAP_sub_li_le`).
* WS3: `siegelWalfisz_proved : siegelWalfisz_obligation`, against the registered statement, and
  the endpoint for `2p + 1` with no premises.

Everything is unconditional. The constants depend on `A`, and the constant in the exponent is
**ineffective**, since the proof goes through Siegel's theorem (Brief 89).
-/

namespace PsiQ2

open Finset ArithmeticFunction
open PsiQ2.MoebiusProgressions (thetaAP thetaAP_succ thetaAP_one primeCountAP_succ primeCountAP_one)

/-! ### WS1: `ψ` to `θ` -/

/-- `ψ(N; q, a)` at a natural `N`: the sum over `1 ⩽ n ⩽ N`, `n ≡ a`. -/
theorem psiAP_natCast (N q a : ℕ) :
    psiAP (N : ℝ) q a = ∑ n ∈ (Icc 1 N).filter (fun n => n ≡ a [MOD q]), Λ n := by
  unfold psiAP; rw [Nat.floor_natCast]

/-- The prime part of `ψ(N; q, a)` is `θ(N; q, a)`. -/
theorem psiAP_prime_part (N q a : ℕ) :
    ∑ n ∈ ((Icc 1 N).filter (fun n => n ≡ a [MOD q])).filter Nat.Prime, Λ n =
      thetaAP N q a := by
  unfold thetaAP
  have hs : ((Icc 1 N).filter (fun n => n ≡ a [MOD q])).filter Nat.Prime =
      (range (N + 1)).filter (fun p => p.Prime ∧ p ≡ a [MOD q]) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_range]
    constructor
    · rintro ⟨⟨⟨_, h2⟩, h3⟩, h4⟩; exact ⟨by omega, h4, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨⟨h2.one_lt.le, by omega⟩, h3⟩, h2⟩
  rw [hs]
  refine sum_congr rfl fun p hp => ?_
  exact vonMangoldt_apply_prime (mem_filter.mp hp).2.1

/-- `ψ(N) − θ(N)` (mathlib's) is the sum of `Λ` over the non-primes `n ⩽ N`. -/
theorem chebyshev_psi_sub_theta_eq (N : ℕ) :
    Chebyshev.psi N - Chebyshev.theta N = ∑ n ∈ (Ioc 0 N).filter (fun n => ¬ n.Prime), Λ n := by
  unfold Chebyshev.psi Chebyshev.theta
  rw [Nat.floor_natCast, ← sum_filter_add_sum_filter_not (Ioc 0 N) Nat.Prime]
  have : ∑ n ∈ (Ioc 0 N).filter Nat.Prime, Λ n = ∑ p ∈ (Ioc 0 N).filter Nat.Prime, Real.log p :=
    sum_congr rfl fun p hp => vonMangoldt_apply_prime (mem_filter.mp hp).2
  rw [this]; ring

/-- **WS1 item 1.** `0 ⩽ ψ(N; q, a) − θ(N; q, a) ⩽ ψ(N) − θ(N) ⩽ 2√N log N` (`N ⩾ 1`): the
non-prime terms of `ψ(N; q, a)` are prime powers `p^k`, `k ⩾ 2`, with weight `Λ ⩾ 0`. -/
theorem psiAP_sub_thetaAP_bounds (N q a : ℕ) (hN : 1 ≤ N) :
    0 ≤ psiAP (N : ℝ) q a - thetaAP N q a ∧
      psiAP (N : ℝ) q a - thetaAP N q a ≤ Chebyshev.psi N - Chebyshev.theta N ∧
      psiAP (N : ℝ) q a - thetaAP N q a ≤ 2 * Real.sqrt N * Real.log N := by
  have hsplit : psiAP (N : ℝ) q a - thetaAP N q a =
      ∑ n ∈ ((Icc 1 N).filter (fun n => n ≡ a [MOD q])).filter (fun n => ¬ n.Prime), Λ n := by
    rw [psiAP_natCast, ← psiAP_prime_part N q a,
      ← sum_filter_add_sum_filter_not ((Icc 1 N).filter (fun n => n ≡ a [MOD q])) Nat.Prime]
    ring
  have hle : psiAP (N : ℝ) q a - thetaAP N q a ≤ Chebyshev.psi N - Chebyshev.theta N := by
    rw [hsplit, chebyshev_psi_sub_theta_eq]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => vonMangoldt_nonneg
    intro n hn
    simp only [mem_filter, mem_Icc, mem_Ioc] at hn ⊢
    exact ⟨⟨by omega, hn.1.1.2⟩, hn.2⟩
  refine ⟨?_, hle, ?_⟩
  · rw [hsplit]; exact sum_nonneg fun n _ => vonMangoldt_nonneg
  · exact hle.trans (Chebyshev.psi_sub_theta_le (by exact_mod_cast hN))

/-- **The eventual inequality** (explicit threshold): for `c ⩾ 0`, `x ⩾ 1` and
`√log x ⩾ 2c + 5`, `2√x (log x + 2) ⩽ x e^{−c√log x}`. -/
theorem sqrt_mul_log_le_exp {c x : ℝ} (hc : 0 ≤ c) (hx : 1 ≤ x)
    (hL : (2 * c + 5) ^ 2 ≤ Real.log x) :
    2 * Real.sqrt x * (Real.log x + 2) ≤ x * Real.exp (-(c * Real.sqrt (Real.log x))) := by
  have hx0 : 0 < x := by linarith
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg hx
  set u := Real.sqrt (Real.log x) with hu
  have hu2 : u ^ 2 = Real.log x := Real.sq_sqrt hL0
  have hu5 : 2 * c + 5 ≤ u := by
    rw [hu]; exact Real.le_sqrt_of_sq_le hL
  have hu0 : 0 ≤ u := by linarith
  -- `2(u² + 2) ⩽ 8 eᵘ`
  have he1 : 2 * (u ^ 2 + 2) ≤ 8 * Real.exp u := by
    have h1 := Real.pow_div_factorial_le_exp u hu0 2
    have h2 : (1 : ℝ) ≤ Real.exp u := Real.one_le_exp hu0
    norm_num [Nat.factorial] at h1
    nlinarith
  -- `8 e^{(1+c)u} ⩽ e^{u²/2} = √x`
  have he2 : 8 * Real.exp ((1 + c) * u) ≤ Real.sqrt x := by
    have hsx : Real.sqrt x = Real.exp (u ^ 2 / 2) := by
      rw [hu2, Real.exp_half, Real.exp_log hx0]
    have h8 : 8 ≤ Real.exp (3 / 2 * u) := by
      have := Real.add_one_le_exp (3 / 2 * u); linarith
    calc 8 * Real.exp ((1 + c) * u) ≤ Real.exp (3 / 2 * u) * Real.exp ((1 + c) * u) :=
          mul_le_mul_of_nonneg_right h8 (Real.exp_pos _).le
      _ = Real.exp (3 / 2 * u + (1 + c) * u) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (u ^ 2 / 2) := Real.exp_le_exp.mpr (by nlinarith)
      _ = Real.sqrt x := hsx.symm
  have hkey : 2 * (u ^ 2 + 2) * Real.exp (c * u) ≤ Real.sqrt x := by
    calc 2 * (u ^ 2 + 2) * Real.exp (c * u) ≤ 8 * Real.exp u * Real.exp (c * u) :=
          mul_le_mul_of_nonneg_right he1 (Real.exp_pos _).le
      _ = 8 * Real.exp ((1 + c) * u) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ Real.sqrt x := he2
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hec : Real.exp (c * u) * Real.exp (-(c * u)) = 1 := by
    rw [← Real.exp_add]; simp
  calc 2 * Real.sqrt x * (Real.log x + 2)
      = Real.sqrt x * (2 * (u ^ 2 + 2) * Real.exp (c * u)) * Real.exp (-(c * u)) := by
        rw [← hu2]; linear_combination (2 * Real.sqrt x * (u ^ 2 + 2)) * hec.symm
    _ ≤ Real.sqrt x * Real.sqrt x * Real.exp (-(c * u)) := by
        gcongr
    _ = x * Real.exp (-(c * u)) := by rw [hsq]

/-- **WS1 item 2: the Siegel–Walfisz theorem for `θ`.** For every `A > 0` there are `K, c > 0`
and an explicit threshold `L₀` (`5`, `((⌈2A⌉₊ + 1)!)²` and `(2c + 5)²`) with
`|θ(N; q, a) − N/φ(q)| ⩽ K N e^{−c√log N}` for natural `N` with `log N ⩾ L₀`, `1 ⩽ q ⩽ (log N)^A`
and `(a, q) = 1`. Unconditional; `c` is ineffective (Siegel's theorem). -/
theorem siegelWalfisz_theta (A : ℝ) (hA : 0 < A) : ∃ K c L₀ : ℝ, 0 < K ∧ 0 < c ∧
    ∀ N : ℕ, L₀ ≤ Real.log N → ∀ q a : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log N ^ A →
      Nat.Coprime a q →
        |thetaAP N q a - N / q.totient| ≤ K * N * Real.exp (-(c * Real.sqrt (Real.log N))) := by
  obtain ⟨K, c, hK, hc, h⟩ := siegelWalfisz_psi A hA
  refine ⟨K + 1, c, max 5 (max (((Nat.factorial (⌈2 * A⌉₊ + 1) : ℕ) : ℝ) ^ 2) ((2 * c + 5) ^ 2)),
    by linarith, hc, fun N hN q a hq hqA ha => ?_⟩
  have h5 : 5 ≤ Real.log N := (le_max_left _ _).trans hN
  have hf : ((Nat.factorial (⌈2 * A⌉₊ + 1) : ℕ) : ℝ) ^ 2 ≤ Real.log N :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hc5 : (2 * c + 5) ^ 2 ≤ Real.log N :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN1 : (1 : ℝ) ≤ N := by
    by_contra hlt
    have : Real.log N ≤ 0 := Real.log_nonpos (Nat.cast_nonneg N) (by linarith)
    linarith
  have hN2 : (2 : ℝ) ≤ N := by
    by_contra hlt
    have : Real.log N < Real.log 2 := Real.log_lt_log (by linarith) (by linarith)
    have := Real.log_two_lt_d9; linarith
  have : NeZero q := ⟨by omega⟩
  have hpsi := h q a ha (N : ℝ) hN2 h5 hf hqA
  obtain ⟨h0, -, hdiff⟩ := psiAP_sub_thetaAP_bounds N q a (by exact_mod_cast hN1)
  have hev := sqrt_mul_log_le_exp hc.le hN1 hc5
  have hlog0 : 0 ≤ Real.log N := by linarith
  have hsq0 : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
  have hd2 : psiAP (N : ℝ) q a - thetaAP N q a ≤ N * Real.exp (-(c * Real.sqrt (Real.log N))) := by
    calc _ ≤ 2 * Real.sqrt N * Real.log N := hdiff
      _ ≤ 2 * Real.sqrt N * (Real.log N + 2) := by nlinarith
      _ ≤ _ := hev
  calc |thetaAP N q a - N / q.totient|
      = |(psiAP (N : ℝ) q a - N / q.totient) - (psiAP (N : ℝ) q a - thetaAP N q a)| := by ring_nf
    _ ≤ |psiAP (N : ℝ) q a - N / q.totient| + |psiAP (N : ℝ) q a - thetaAP N q a| := abs_sub _ _
    _ ≤ K * N * Real.exp (-(c * Real.sqrt (Real.log N))) +
        N * Real.exp (-(c * Real.sqrt (Real.log N))) := by
        rw [abs_of_nonneg h0]; exact add_le_add hpsi hd2
    _ = (K + 1) * N * Real.exp (-(c * Real.sqrt (Real.log N))) := by ring

/-! ### WS2: `θ` to `π` -/

/-- `w_n = 1/log n − 1/log(n + 1)`. -/
noncomputable def invLogStep (n : ℕ) : ℝ := 1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)

theorem invLogStep_nonneg {n : ℕ} (hn : 2 ≤ n) : 0 ≤ invLogStep n := by
  unfold invLogStep
  have h1 : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have h2 : Real.log n ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log (by positivity) (by linarith)
  have := one_div_le_one_div_of_le h1 h2
  linarith

/-- `Σ_{2⩽n<N} w_n = 1/log 2 − 1/log N` (telescoping). -/
theorem sum_invLogStep (N : ℕ) (hN : 2 ≤ N) :
    ∑ n ∈ Ico 2 N, invLogStep n = 1 / Real.log 2 - 1 / Real.log N := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Ico_succ_top hn, ih]; unfold invLogStep; push_cast; ring

/-- `Σ_{2⩽n<N} w_n ⩽ 2`. -/
theorem sum_invLogStep_le (N : ℕ) (hN : 2 ≤ N) : ∑ n ∈ Ico 2 N, invLogStep n ≤ 2 := by
  rw [sum_invLogStep N hN]
  have hl2 := Real.log_two_gt_d9
  have h0 : 0 ≤ 1 / Real.log N := by
    have : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    positivity
  have h1 : 1 / Real.log 2 ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  linarith

/-- **WS2 item 1: the inverted Abel identity.** For `N ⩾ 2`,
`π(N; q, a) = θ(N; q, a)/log N + Σ_{2⩽n<N} θ(n; q, a)(1/log n − 1/log(n + 1))`. By induction on
`N` (summation by parts on the prime indicator), not through `thetaAP_eq_abel`. -/
theorem primeCountAP_eq_inv_abel (q a N : ℕ) (hN : 2 ≤ N) :
    (primeCountAP N q a : ℝ) = thetaAP N q a / Real.log N +
      ∑ n ∈ Ico 2 N, thetaAP n q a * invLogStep n := by
  induction N, hN using Nat.le_induction with
  | base =>
    have h1 := primeCountAP_succ 1 q a
    have h2 := thetaAP_succ 1 q a
    rw [primeCountAP_one, Nat.cast_zero, zero_add] at h1
    rw [thetaAP_one, zero_add] at h2
    have e : (1 : ℕ) + 1 = 2 := rfl
    rw [e] at h1 h2
    rw [h1, h2, Finset.Ico_self, Finset.sum_empty, add_zero]
    have hl : Real.log (((1 : ℕ) : ℝ) + 1) = Real.log ((2 : ℕ) : ℝ) := by norm_num
    have hpos : 0 < Real.log ((2 : ℕ) : ℝ) := Real.log_pos (by norm_num)
    rw [hl]
    split_ifs
    · rw [div_self hpos.ne']
    · rw [zero_div]
  | succ n hn ih =>
    rw [primeCountAP_succ, thetaAP_succ, sum_Ico_succ_top hn, ih]
    have hlog : Real.log (((n + 1 : ℕ) : ℝ)) = Real.log ((n : ℝ) + 1) := by push_cast; rfl
    have hpos : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith)
    have hpos' : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [hlog]
    unfold invLogStep
    split_ifs
    · field_simp; ring
    · field_simp; ring

/-- The same transform of `n ↦ n` (the main term, times `φ(q)`):
`M(N) = N/log N + Σ_{2⩽n<N} n(1/log n − 1/log(n + 1))`. -/
noncomputable def liMain (N : ℕ) : ℝ := N / Real.log N + ∑ n ∈ Ico 2 N, (n : ℝ) * invLogStep n

/-- `1/log t` is integrable on `[a, b]` for `a, b ⩾ 2`. -/
theorem inv_log_intervalIntegrable {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    IntervalIntegrable (fun t => (Real.log t)⁻¹) MeasureTheory.volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  refine ContinuousOn.inv₀ (Real.continuousOn_log.mono ?_) ?_
  · intro t ht
    rw [Set.mem_uIcc] at ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    rcases ht with h | h <;> intro h0 <;> linarith
  · intro t ht
    rw [Set.mem_uIcc] at ht
    exact (Real.log_pos (by rcases ht with h | h <;> linarith)).ne'

/-- `1/log(n + 1) ⩽ li(n + 1) − li(n) ⩽ 1/log n` for `n ⩾ 2`. -/
theorem logIntegral_succ_sub_bounds (n : ℕ) (hn : 2 ≤ n) :
    1 / Real.log ((n : ℝ) + 1) ≤ logIntegral ((n : ℝ) + 1) - logIntegral n ∧
      logIntegral ((n : ℝ) + 1) - logIntegral n ≤ 1 / Real.log n := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hdiff : logIntegral ((n : ℝ) + 1) - logIntegral n =
      ∫ t in (n : ℝ)..((n : ℝ) + 1), (Real.log t)⁻¹ := by
    unfold logIntegral
    exact intervalIntegral.integral_interval_sub_left
      (inv_log_intervalIntegrable le_rfl (by linarith)) (inv_log_intervalIntegrable le_rfl hn2)
  have hI := inv_log_intervalIntegrable (a := (n : ℝ)) (b := (n : ℝ) + 1) hn2 (by linarith)
  have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
  rw [hdiff]
  constructor
  · have := intervalIntegral.integral_mono_on (a := (n : ℝ)) (b := (n : ℝ) + 1)
      (f := fun _ => 1 / Real.log ((n : ℝ) + 1)) (g := fun t => (Real.log t)⁻¹) (by linarith)
      intervalIntegrable_const hI (fun t ht => by
        have h1 : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
        have h2 : Real.log t ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log (by linarith [ht.1]) ht.2
        rw [one_div]; exact inv_anti₀ h1 h2)
    simpa using this
  · have := intervalIntegral.integral_mono_on (a := (n : ℝ)) (b := (n : ℝ) + 1)
      (f := fun t => (Real.log t)⁻¹) (g := fun _ => 1 / Real.log n) (by linarith)
      hI intervalIntegrable_const (fun t ht => by
        have h2 : Real.log n ≤ Real.log t := Real.log_le_log (by linarith) ht.1
        rw [one_div]; exact inv_anti₀ hlogn h2)
    simpa using this

/-- **WS2 item 2: the main term against `li`, to `O(1)`.** For `N ⩾ 2`,
`1/log 2 + 1/log N ⩽ M(N) − li(N) ⩽ 2/log 2`; in particular `|M(N) − li(N)| ⩽ 3`, with an absolute
constant. By telescoping: `D(N + 1) − D(N) = 1/log(N + 1) − ∫_N^{N+1} dt/log t ∈ [−w_N, 0]`. -/
theorem liMain_sub_logIntegral_bounds (N : ℕ) (hN : 2 ≤ N) :
    1 / Real.log 2 + 1 / Real.log N ≤ liMain N - logIntegral N ∧
      liMain N - logIntegral N ≤ 2 / Real.log 2 := by
  induction N, hN using Nat.le_induction with
  | base =>
    have h0 : logIntegral ((2 : ℕ) : ℝ) = 0 := by
      unfold logIntegral; norm_num
    have e : liMain 2 - logIntegral ((2 : ℕ) : ℝ) = 2 / Real.log 2 := by
      unfold liMain; rw [h0, Finset.Ico_self, Finset.sum_empty]; push_cast; ring
    rw [e]
    exact ⟨le_of_eq (by push_cast; ring), le_rfl⟩
  | succ n hn ih =>
    obtain ⟨hlo, hhi⟩ := logIntegral_succ_sub_bounds n hn
    have hcast : logIntegral (((n + 1 : ℕ) : ℝ)) = logIntegral ((n : ℝ) + 1) := by push_cast; rfl
    have hlog : Real.log (((n + 1 : ℕ) : ℝ)) = Real.log ((n : ℝ) + 1) := by push_cast; rfl
    have hpos : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith)
    have hstep : liMain (n + 1) - logIntegral (((n + 1 : ℕ) : ℝ)) =
        (liMain n - logIntegral n) + 1 / Real.log ((n : ℝ) + 1) -
          (logIntegral ((n : ℝ) + 1) - logIntegral n) := by
      unfold liMain
      rw [sum_Ico_succ_top hn, hcast, hlog]
      unfold invLogStep
      push_cast
      ring
    rw [hstep, hlog]
    obtain ⟨ih1, ih2⟩ := ih
    constructor <;> linarith

/-- `0 ⩽ θ(n; q, a) ⩽ (n + 1) log n` (`n ⩾ 1`). -/
theorem thetaAP_bounds (n q a : ℕ) (hn : 1 ≤ n) :
    0 ≤ thetaAP n q a ∧ thetaAP n q a ≤ ((n : ℝ) + 1) * Real.log n := by
  unfold thetaAP
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  constructor
  · exact sum_nonneg fun p hp =>
      Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.1.one_lt.le)
  · have hle : ∀ p ∈ (range (n + 1)).filter (fun p => p.Prime ∧ p ≡ a [MOD q]),
        Real.log p ≤ Real.log n := by
      intro p hp
      have hp' := mem_filter.mp hp
      have h1 : (0 : ℝ) < p := by exact_mod_cast hp'.2.1.pos
      have h2 : (p : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hp'.1)
      exact Real.log_le_log h1 h2
    calc _ ≤ ((range (n + 1)).filter (fun p => p.Prime ∧ p ≡ a [MOD q])).card • Real.log n :=
          sum_le_card_nsmul _ _ _ hle
      _ ≤ (n + 1 : ℕ) • Real.log n := by
          refine nsmul_le_nsmul_left hlog0 ?_
          exact (card_filter_le _ _).trans (card_range _).le
      _ = ((n : ℝ) + 1) * Real.log n := by rw [nsmul_eq_mul]; push_cast; ring

/-- **WS2 item 3, the error transform (exact).** For `N ⩾ 2`, with `E(n) = θ(n; q, a) − n/φ(q)`:
`π(N; q, a) − li(N)/φ(q) = E(N)/log N + Σ_{2⩽n<N} E(n) w_n + (M(N) − li(N))/φ(q)`. -/
theorem primeCountAP_sub_li_eq (q a N : ℕ) (hN : 2 ≤ N) :
    (primeCountAP N q a : ℝ) - logIntegral N / q.totient =
      (thetaAP N q a - N / q.totient) / Real.log N +
        ∑ n ∈ Ico 2 N, (thetaAP n q a - n / q.totient) * invLogStep n +
        (liMain N - logIntegral N) / q.totient := by
  rw [primeCountAP_eq_inv_abel q a N hN]
  have h1 : ∑ n ∈ Ico 2 N, (thetaAP n q a - n / q.totient) * invLogStep n =
      ∑ n ∈ Ico 2 N, thetaAP n q a * invLogStep n -
        (∑ n ∈ Ico 2 N, (n : ℝ) * invLogStep n) / q.totient := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    exact sum_congr rfl fun n _ => by ring
  rw [h1]
  unfold liMain
  ring

/-- **The per-term bound, uniform in `q`** (§47.0 item 5). Suppose the Siegel–Walfisz bound for
`θ` holds at level `2A` with `K, c, L₀`. If `log N ⩾ max(2L₀, 4)`, `1 ⩽ q ⩽ (log N)^A` and
`(a, q) = 1`, then for every `2 ⩽ n ⩽ N`,
`|θ(n; q, a) − n/φ(q)| ⩽ K N e^{−(c/2)√log N} + 2√N (log N + 1)`: by the hypothesis for `n > √N`
(where `(log n)^{2A} ⩾ (log N)^A ⩾ q`) and trivially for `n ⩽ √N`. -/
theorem abs_thetaAP_sub_le {A K c L₀ : ℝ} (hA : 0 < A) (hK : 0 < K) (hc : 0 < c)
    (hθ : ∀ N : ℕ, L₀ ≤ Real.log N → ∀ q a : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log N ^ (2 * A) →
      Nat.Coprime a q →
        |thetaAP N q a - N / q.totient| ≤ K * N * Real.exp (-(c * Real.sqrt (Real.log N))))
    {N : ℕ} (hN : max (2 * L₀) 4 ≤ Real.log N) {q a : ℕ} (hq : 1 ≤ q)
    (hqA : (q : ℝ) ≤ Real.log N ^ A) (ha : Nat.Coprime a q) {n : ℕ} (hn2 : 2 ≤ n)
    (hnN : n ≤ N) :
    |thetaAP n q a - n / q.totient| ≤
      K * N * Real.exp (-(c / 2 * Real.sqrt (Real.log N))) + 2 * Real.sqrt N * (Real.log N + 1) := by
  have h4 : 4 ≤ Real.log N := (le_max_right _ _).trans hN
  have hL0 : 2 * L₀ ≤ Real.log N := (le_max_left _ _).trans hN
  have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hnN' : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have hN0 : (0 : ℝ) < N := by linarith
  have hphi : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hsN : 1 ≤ Real.sqrt N := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  have hlogN : 0 ≤ Real.log N := by linarith
  have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
  have hlognN : Real.log n ≤ Real.log N := Real.log_le_log (by linarith) hnN'
  have hexp0 : 0 ≤ K * N * Real.exp (-(c / 2 * Real.sqrt (Real.log N))) := by positivity
  have hsq0 : 0 ≤ 2 * Real.sqrt N * (Real.log N + 1) := by positivity
  obtain ⟨hθ0, hθle⟩ := thetaAP_bounds n q a (by omega)
  have hnφ0 : 0 ≤ (n : ℝ) / q.totient := by positivity
  have hnφ : (n : ℝ) / q.totient ≤ n := div_le_self (by linarith) hphi
  by_cases hsmall : (n : ℝ) ≤ Real.sqrt N
  · -- the trivial bound
    have habs : |thetaAP n q a - n / q.totient| ≤ thetaAP n q a + n / q.totient :=
      abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have h1 : ((n : ℝ) + 1) * Real.log n ≤ 2 * Real.sqrt N * Real.log N := by
      have : (n : ℝ) + 1 ≤ 2 * Real.sqrt N := by linarith
      calc ((n : ℝ) + 1) * Real.log n ≤ (2 * Real.sqrt N) * Real.log N :=
            mul_le_mul this hlognN hlogn.le (by positivity)
        _ = _ := by ring
    have : thetaAP n q a + n / q.totient ≤ 2 * Real.sqrt N * (Real.log N + 1) := by nlinarith
    linarith
  · -- the Siegel–Walfisz bound at level `2A`
    have hlt : Real.sqrt N < n := not_le.mp hsmall
    have hsq : (N : ℝ) < (n : ℝ) ^ 2 := by
      have := Real.sq_sqrt hN0.le
      nlinarith [Real.sqrt_nonneg (N : ℝ)]
    have hhalf : Real.log N / 2 ≤ Real.log n := by
      have := Real.log_lt_log hN0 hsq
      rw [Real.log_pow] at this
      push_cast at this
      linarith
    have hLn : L₀ ≤ Real.log n := by linarith
    have hqn : (q : ℝ) ≤ Real.log n ^ (2 * A) := by
      have hb : 0 ≤ Real.log N / 2 := by linarith
      calc (q : ℝ) ≤ Real.log N ^ A := hqA
        _ ≤ ((Real.log N / 2) ^ 2) ^ A :=
            Real.rpow_le_rpow hlogN (by nlinarith) hA.le
        _ = (Real.log N / 2) ^ (2 * A) := by
            rw [Real.rpow_mul hb, Real.rpow_two]
        _ ≤ Real.log n ^ (2 * A) := Real.rpow_le_rpow hb hhalf (by linarith)
    have hb := hθ n hLn q a hq hqn ha
    have hsqrt : Real.sqrt (Real.log N) / 2 ≤ Real.sqrt (Real.log n) := by
      apply Real.le_sqrt_of_sq_le
      have := Real.sq_sqrt hlogN
      nlinarith
    have hexp : Real.exp (-(c * Real.sqrt (Real.log n))) ≤
        Real.exp (-(c / 2 * Real.sqrt (Real.log N))) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have : K * n * Real.exp (-(c * Real.sqrt (Real.log n))) ≤
        K * N * Real.exp (-(c / 2 * Real.sqrt (Real.log N))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hnN' hK.le) hexp (Real.exp_pos _).le (by positivity)
    linarith

/-- **WS2 item 3, the bound.** Under the hypotheses of `abs_thetaAP_sub_le`,
`|π(N; q, a) − li(N)/φ(q)| ⩽ 3(K N e^{−(c/2)√log N} + 2√N (log N + 1)) + 3`, uniformly in `q`
and `a`. -/
theorem primeCountAP_sub_li_le {A K c L₀ : ℝ} (hA : 0 < A) (hK : 0 < K) (hc : 0 < c)
    (hθ : ∀ N : ℕ, L₀ ≤ Real.log N → ∀ q a : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log N ^ (2 * A) →
      Nat.Coprime a q →
        |thetaAP N q a - N / q.totient| ≤ K * N * Real.exp (-(c * Real.sqrt (Real.log N))))
    {N : ℕ} (hN : max (2 * L₀) 4 ≤ Real.log N) {q a : ℕ} (hq : 1 ≤ q)
    (hqA : (q : ℝ) ≤ Real.log N ^ A) (ha : Nat.Coprime a q) :
    |(primeCountAP N q a : ℝ) - logIntegral N / q.totient| ≤
      3 * (K * N * Real.exp (-(c / 2 * Real.sqrt (Real.log N))) +
        2 * Real.sqrt N * (Real.log N + 1)) + 3 := by
  have h4 : 4 ≤ Real.log N := (le_max_right _ _).trans hN
  have hN2r : (2 : ℝ) ≤ N := by
    by_contra hlt
    have : Real.log N < Real.log 2 := by
      rcases eq_or_lt_of_le (Nat.cast_nonneg N : (0 : ℝ) ≤ N) with h0 | h0
      · rw [← h0, Real.log_zero]; exact Real.log_pos (by norm_num)
      · exact Real.log_lt_log h0 (by linarith)
    have := Real.log_two_lt_d9; linarith
  have hN2 : 2 ≤ N := by exact_mod_cast hN2r
  have hphi : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  set B := K * N * Real.exp (-(c / 2 * Real.sqrt (Real.log N))) +
    2 * Real.sqrt N * (Real.log N + 1) with hB
  have hE : ∀ n ∈ Icc 2 N, |thetaAP n q a - n / q.totient| ≤ B := fun n hn =>
    abs_thetaAP_sub_le hA hK hc hθ hN hq hqA ha (mem_Icc.mp hn).1 (mem_Icc.mp hn).2
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hE N (mem_Icc.mpr ⟨hN2, le_rfl⟩))
  rw [primeCountAP_sub_li_eq q a N hN2]
  -- the three pieces
  have hp1 : |(thetaAP N q a - N / q.totient) / Real.log N| ≤ B := by
    rw [abs_div, abs_of_pos (by linarith : 0 < Real.log N)]
    exact (div_le_self (abs_nonneg _) (by linarith)).trans (hE N (mem_Icc.mpr ⟨hN2, le_rfl⟩))
  have hp2 : |∑ n ∈ Ico 2 N, (thetaAP n q a - n / q.totient) * invLogStep n| ≤ 2 * B := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ n ∈ Ico 2 N, |(thetaAP n q a - n / q.totient) * invLogStep n|
        ≤ ∑ n ∈ Ico 2 N, B * invLogStep n := by
          refine sum_le_sum fun n hn => ?_
          have hn' := mem_Ico.mp hn
          rw [abs_mul, abs_of_nonneg (invLogStep_nonneg hn'.1)]
          exact mul_le_mul_of_nonneg_right (hE n (mem_Icc.mpr ⟨hn'.1, hn'.2.le⟩))
            (invLogStep_nonneg hn'.1)
      _ = B * ∑ n ∈ Ico 2 N, invLogStep n := by rw [Finset.mul_sum]
      _ ≤ B * 2 := mul_le_mul_of_nonneg_left (sum_invLogStep_le N hN2) hB0
      _ = 2 * B := by ring
  have hp3 : |(liMain N - logIntegral N) / q.totient| ≤ 3 := by
    obtain ⟨h1, h2⟩ := liMain_sub_logIntegral_bounds N hN2
    have hl2 := Real.log_two_gt_d9
    have hpos : 0 < 1 / Real.log 2 + 1 / Real.log N := by
      have : 0 < Real.log N := by linarith
      positivity
    have h3 : 2 / Real.log 2 ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
    rw [abs_div, abs_of_nonneg (by linarith), abs_of_pos (by linarith)]
    exact (div_le_self (by linarith) hphi).trans (by linarith)
  calc _ ≤ |(thetaAP N q a - N / q.totient) / Real.log N +
          ∑ n ∈ Ico 2 N, (thetaAP n q a - n / q.totient) * invLogStep n| +
        |(liMain N - logIntegral N) / q.totient| := abs_add_le _ _
    _ ≤ (|(thetaAP N q a - N / q.totient) / Real.log N| +
          |∑ n ∈ Ico 2 N, (thetaAP n q a - n / q.totient) * invLogStep n|) + 3 := by
        gcongr; exact abs_add_le _ _
    _ ≤ (B + 2 * B) + 3 := by gcongr
    _ = 3 * B + 3 := by ring

/-! ### WS3: the registered obligation, and the endpoint for `2p + 1` -/

/-- From the bound of `primeCountAP_sub_li_le` to the registered shape, at
`√log N ⩾ c + 5`: `3(K N e + 2√N(log N + 1)) + 3 ⩽ (3K + 3) N e`, with `e = e^{−(c/2)√log N}`. -/
theorem sw_error_absorb {K c : ℝ} (hc : 0 < c) {N : ℕ}
    (hN : (c + 5) ^ 2 ≤ Real.log N) (hN1 : (1 : ℝ) ≤ N) :
    3 * (K * N * Real.exp (-(c / 2 * Real.sqrt (Real.log N))) +
        2 * Real.sqrt N * (Real.log N + 1)) + 3 ≤
      (3 * K + 3) * N * Real.exp (-(c / 2) * Real.sqrt (Real.log N)) := by
  have hev := sqrt_mul_log_le_exp (c := c / 2) (by linarith) hN1 (by
    have : (2 * (c / 2) + 5) = c + 5 := by ring
    rw [this]; exact hN)
  have hs1 : 1 ≤ Real.sqrt (N : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hN1
  have hneg : -(c / 2) * Real.sqrt (Real.log N) = -(c / 2 * Real.sqrt (Real.log N)) := by ring
  rw [hneg]
  have h3 : 3 * (2 * Real.sqrt N * (Real.log N + 1)) + 3 ≤ 3 * (2 * Real.sqrt N * (Real.log N + 2)) := by
    nlinarith
  nlinarith

/-- **WS3: the Siegel–Walfisz theorem in the registered form, proved.** The frozen
`siegelWalfisz_obligation` (Brief 49), the statement imported, not restated: for every `A > 0`
there are `C, c > 0` and `x₀` with `|π(x; q, a) − li(x)/φ(q)| ⩽ C x e^{−c√log x}` for `x ⩾ x₀`,
`1 ⩽ q ⩽ (log x)^A` and `(a, q) = 1`. Unconditional. `C` and `c` depend on `A`; `c` is
**ineffective**, since the proof goes through Siegel's theorem (Brief 89). -/
theorem siegelWalfisz_proved : siegelWalfisz_obligation := by
  intro A hA
  obtain ⟨K, c, L₀, hK, hc, hθ⟩ := siegelWalfisz_theta (2 * A) (by linarith)
  set T := max (max (2 * L₀) 4) ((c + 5) ^ 2) with hT
  refine ⟨3 * K + 3, c / 2, by linarith, by linarith, ⌈Real.exp T⌉₊,
    fun x hx q a hq hqA ha => ?_⟩
  have hxe : Real.exp T ≤ x := (Nat.ceil_le).mp hx
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos T) hxe
  have hlog : T ≤ Real.log x := by
    rw [← Real.log_exp T]; exact Real.log_le_log (Real.exp_pos T) hxe
  have hT1 : max (2 * L₀) 4 ≤ Real.log x := (le_max_left _ _).trans hlog
  have hT2 : (c + 5) ^ 2 ≤ Real.log x := (le_max_right _ _).trans hlog
  have hx1 : (1 : ℝ) ≤ x := by
    by_contra h
    have : Real.log x < 0 := Real.log_neg hx0 (by linarith)
    have : (4 : ℝ) ≤ Real.log x := (le_max_right _ _).trans hT1
    linarith
  exact (primeCountAP_sub_li_le (A := A) hA hK hc hθ hT1 hq hqA ha).trans
    (sw_error_absorb (K := K) hc hT2 hx1)

/-- **The endpoint for `2p + 1`, with no premises.** There are infinitely many primes `p` with
`2p + 1` having at most two prime factors counted with multiplicity: for every `P₀` there is a
prime `p > P₀` with `IsAlmostPrime 2 (2p + 1)`. The Chen-type theorem for the linear form
`2p + 1`, a formalisation of known mathematics, by Brief 82's
`exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz` and `siegelWalfisz_proved`.
Unconditional; its implicit constants are ineffective (Siegel's theorem), and it is an existence
statement that gives no explicit `p`. It does not show that infinitely many Sophie Germain primes
exist: the Sophie Germain conjecture remains open, and the parity barrier is untouched. -/
theorem exists_prime_almostPrime_two_mul_add_one :
    ∀ P₀ : ℕ, ∃ p, P₀ < p ∧ p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) :=
  exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz siegelWalfisz_proved

/-- The same, as a set: `{p | p prime, 2p + 1 has at most two prime factors}` is infinite.
Unconditional, ineffective; not a statement about Sophie Germain primes. -/
theorem infinite_prime_almostPrime_two_mul_add_one :
    Set.Infinite {p : ℕ | p.Prime ∧ IsAlmostPrime 2 (2 * p + 1)} := by
  refine Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ => ?_
  obtain ⟨p, hp, hpr, hap⟩ := exists_prime_almostPrime_two_mul_add_one B
  exact absurd (hB ⟨hpr, hap⟩) (not_le.mpr hp)

end PsiQ2
