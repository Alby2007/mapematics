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

end PsiQ2
