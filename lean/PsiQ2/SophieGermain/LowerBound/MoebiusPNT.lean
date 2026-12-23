import PsiQ2.SophieGermain.LowerBound.MeanValueElementary

/-!
# Theorem 13.2, part 2: the case `κ = −1` from Siegel–Walfisz (Brief 70)

This file derives the case `κ = −1` of `theorem13_2_obligation` from
`siegelWalfisz_obligation`, in three steps:

1. **The Prime Number Theorem with log-power error** (`pntLogPowerError`), as the case
   `q = 1` of Siegel–Walfisz: `|ψ(y) − y| ⩽ C y/(log y)^A` for every real `y ⩾ 2`.
   `ψ` is mathlib's `Chebyshev.psi`.
2. **The Möbius sum** (`moebius_sum_le_of_pnt`): `|Σ_{n⩽x} μ(n)| ⩽ B x/(log x)^A`, by an
   elementary induction from `μ log = −μ ∗ (Λ − 1) − δ`.
3. **Exercise 14.9 at `κ = −1`**: `f = μ ∗ g` with `g = f ∗ 1`, Exercise 14.8 (Brief 69) at
   `k = 2` for `g`, and the split of `Σ_{ab⩽x} μ(a) g(b)` at `a ⩽ x^{1/4}`.

Then `theorem13_2_obligation` follows from `siegelWalfisz_obligation`, through
`theorem13_2_obligation_iff` and the case `κ = 0` (Brief 69).

**Conditional.** Every result past step 1 assumes a hypothesis about primes: the Prime Number
Theorem with log-power error, and through it Siegel–Walfisz, which is not proved here. Its
proof in the literature rests on Siegel's theorem, so no constant downstream of it is
effective. The route of step 2 is the reviewer's derivation (Brief 69 spec, appendix A2), a
standard kind of elementary argument written out; it is not new mathematics.
`theorem13_2_obligation`, `corollary13_4_obligation` and `smallConductorInput_obligation`
become reduced (implied by Siegel–Walfisz), not proved, and stay registered and frozen.
This is not the Sophie Germain conjecture and not evidence for it; it discharges none of
`wellFactorableBV_obligation`, `typeI_obligation` or the Chen-chain inputs.
-/

namespace PsiQ2

open Finset ArithmeticFunction

noncomputable section

namespace MoebiusPNT

open MeanValueElementary

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

section PNT

/-! ## The Prime Number Theorem with log-power error -/

/-- **The Prime Number Theorem with log-power error**, for every real `y ⩾ 2`:
for every `A > 0` there is `C` with `|ψ(y) − y| ⩽ C y/(log y)^A`. `ψ` is mathlib's
`Chebyshev.psi`. A named hypothesis, not an obligation: `pntLogPowerError_of_siegelWalfisz`
proves it from `siegelWalfisz_obligation`. -/
def pntLogPowerError : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ y : ℝ, 2 ≤ y →
    |Chebyshev.psi y - y| ≤ C * y / Real.log y ^ A

/-- `θ(N; 1, 0)` of Brief 67 is mathlib's `θ(N)`. -/
theorem thetaAP_one_zero (N : ℕ) : MoebiusProgressions.thetaAP N 1 0 = Chebyshev.theta N := by
  unfold MoebiusProgressions.thetaAP Chebyshev.theta
  rw [Nat.floor_natCast]
  refine sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [mem_filter, mem_range, mem_Ioc, Nat.modEq_one, and_true]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h2.pos, by omega⟩, h2⟩
  · rintro ⟨⟨_, h1⟩, h2⟩
    exact ⟨by omega, h2⟩

/-- `log y ⩽ (A + 1)^{A+1} y/(log y)^A` for `y > 1`. -/
theorem log_le_div_log_rpow (y A : ℝ) (hy : 1 < y) (hA : 0 < A) :
    Real.log y ≤ (A + 1) ^ (A + 1) * y / Real.log y ^ A := by
  have hℓ : 0 < Real.log y := Real.log_pos hy
  have hPa := Real.rpow_pos_of_pos hℓ A
  rw [le_div_iff₀ hPa]
  have h := log_rpow_le y (A + 1) 1 hy.le (by linarith) one_pos
  rw [div_one, Real.rpow_one, Real.rpow_add_one hℓ.ne'] at h
  linarith

/-- `√y log y ⩽ (2(A + 1))^{A+1} y/(log y)^A` for `y > 1`. -/
theorem sqrt_mul_log_le (y A : ℝ) (hy : 1 < y) (hA : 0 < A) :
    Real.sqrt y * Real.log y ≤ (2 * (A + 1)) ^ (A + 1) * y / Real.log y ^ A := by
  have hℓ : 0 < Real.log y := Real.log_pos hy
  have hPa := Real.rpow_pos_of_pos hℓ A
  rw [le_div_iff₀ hPa]
  have hlr := log_rpow_le y (A + 1) (1 / 2) hy.le (by linarith) (by norm_num)
  rw [show (A + 1) / (1 / 2 : ℝ) = 2 * (A + 1) by ring, ← Real.sqrt_eq_rpow,
    Real.rpow_add_one hℓ.ne'] at hlr
  have hsq0 := Real.sqrt_nonneg y
  have h := mul_le_mul_of_nonneg_left hlr hsq0
  have he : Real.sqrt y * ((2 * (A + 1)) ^ (A + 1) * Real.sqrt y) =
      (2 * (A + 1)) ^ (A + 1) * y := by
    calc Real.sqrt y * ((2 * (A + 1)) ^ (A + 1) * Real.sqrt y)
        = (2 * (A + 1)) ^ (A + 1) * (Real.sqrt y * Real.sqrt y) := by ring
      _ = (2 * (A + 1)) ^ (A + 1) * y := by rw [Real.mul_self_sqrt (by linarith)]
  nlinarith

/-- `1 ⩽ A^A y/(log y)^A` for `y > 1`. -/
theorem one_le_div_log_rpow (y A : ℝ) (hy : 1 < y) (hA : 0 < A) :
    1 ≤ A ^ A * y / Real.log y ^ A := by
  have hℓ : 0 < Real.log y := Real.log_pos hy
  have hPa := Real.rpow_pos_of_pos hℓ A
  rw [le_div_iff₀ hPa, one_mul]
  have h := log_rpow_le y A 1 hy.le hA one_pos
  rwa [div_one, Real.rpow_one] at h

/-- **Absorbing small arguments**: a bound `c₀N` for all `N ⩾ 2` and a bound `CN/(log N)^A`
for `N ⩾ N₂` give a bound `C′N/(log N)^A` for all `N ⩾ 2`. -/
theorem absorb_small (E : ℕ → ℝ) (A c₀ C : ℝ) (hA : 0 ≤ A) (hc₀ : 0 ≤ c₀) (N₂ : ℕ)
    (htriv : ∀ N : ℕ, 2 ≤ N → |E N| ≤ c₀ * N)
    (hbig : ∀ N : ℕ, N₂ ≤ N → 2 ≤ N → |E N| ≤ C * N / Real.log N ^ A) :
    ∀ N : ℕ, 2 ≤ N →
      |E N| ≤ (|C| + c₀ * Real.log (max N₂ 2 : ℕ) ^ A) * N / Real.log N ^ A := by
  intro N hN
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hℓ : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hPa := Real.rpow_pos_of_pos hℓ A
  have hM1 : (1 : ℝ) < (max N₂ 2 : ℕ) := by exact_mod_cast (by omega : 1 < max N₂ 2)
  have hlM : 0 < Real.log (max N₂ 2 : ℕ) := Real.log_pos hM1
  have hQ : 0 ≤ c₀ * Real.log (max N₂ 2 : ℕ) ^ A := mul_nonneg hc₀ (Real.rpow_nonneg hlM.le _)
  by_cases hbN : N₂ ≤ N
  · refine (hbig N hbN hN).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ hN0) hPa.le)
    linarith [le_abs_self C]
  · rw [not_le] at hbN
    rw [le_div_iff₀ hPa]
    have hlt : Real.log N ≤ Real.log (max N₂ 2 : ℕ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < N))
        (by exact_mod_cast (by omega : N ≤ max N₂ 2))
    have hpow : Real.log N ^ A ≤ Real.log (max N₂ 2 : ℕ) ^ A :=
      Real.rpow_le_rpow hℓ.le hlt hA
    have h1 := mul_le_mul (htriv N hN) hpow hPa.le (mul_nonneg hc₀ hN0)
    have h2 : 0 ≤ |C| * N := mul_nonneg (abs_nonneg C) hN0
    nlinarith

/-- **The θ bound at natural arguments** from Siegel–Walfisz at `q = 1`:
`|θ(N) − N| ⩽ C N/(log N)^A` for every `N ⩾ 2`. -/
theorem theta_nat_bound (h : siegelWalfisz_obligation) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → |Chebyshev.theta N - N| ≤ C * N / Real.log N ^ A := by
  obtain ⟨K, N₁, hK⟩ := MoebiusProgressions.theta_bound h 1 A one_pos hA
  have hbig : ∀ N : ℕ, max N₁ 3 ≤ N → 2 ≤ N → |Chebyshev.theta N - N| ≤
      (|K| + 4 * (A + 1) ^ (A + 1)) * N / Real.log N ^ A := by
    intro N hN _
    have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast (le_max_right _ _).trans hN
    have hℓ1 : 1 ≤ Real.log N := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have hℓ : 0 < Real.log N := by linarith
    have hPa := Real.rpow_pos_of_pos hℓ A
    have hq : ((1 : ℕ) : ℝ) ≤ Real.log N ^ (1 : ℝ) := by rw [Real.rpow_one]; simpa using hℓ1
    have h1 := hK N ((le_max_left _ _).trans hN) 1 0 le_rfl hq (Nat.coprime_one_right 0)
    rw [thetaAP_one_zero, Nat.totient_one, Nat.cast_one, div_one] at h1
    have h2 := MoebiusProgressions.abs_liAbel_sub_le N (by omega)
    have h3 := log_le_div_log_rpow N A (by linarith) hA
    have hK' : K * N / Real.log N ^ A ≤ |K| * N / Real.log N ^ A :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self K) (by linarith))
        hPa.le
    have hsplit : (|K| + 4 * (A + 1) ^ (A + 1)) * N / Real.log N ^ A =
        |K| * N / Real.log N ^ A + 4 * ((A + 1) ^ (A + 1) * N / Real.log N ^ A) := by ring
    calc |Chebyshev.theta N - N|
        ≤ |Chebyshev.theta N - MoebiusProgressions.liAbel N| +
            |MoebiusProgressions.liAbel N - N| := abs_sub_le _ _ _
      _ ≤ |K| * N / Real.log N ^ A + 4 * ((A + 1) ^ (A + 1) * N / Real.log N ^ A) := by
          linarith
      _ = _ := hsplit.symm
  have htriv : ∀ N : ℕ, 2 ≤ N → |Chebyshev.theta N - N| ≤ (Real.log 4 + 1) * N := by
    intro N _
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h0 := Chebyshev.theta_nonneg (N : ℝ)
    have h1 := Chebyshev.theta_le_log4_mul_x hN0
    rw [abs_le]
    constructor <;> nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  exact ⟨_, absorb_small (fun N => Chebyshev.theta N - N) A (Real.log 4 + 1) _ hA.le
    (by positivity) (max N₁ 3) htriv hbig⟩

/-- `|ψ(y) − θ(y)| ⩽ (2(A+1))^{A+1}·2 y/(log y)^A` for `y > 1`. -/
theorem abs_psi_sub_theta_le (y A : ℝ) (hy : 1 < y) (hA : 0 < A) :
    |Chebyshev.psi y - Chebyshev.theta y| ≤ 2 * (2 * (A + 1)) ^ (A + 1) * y / Real.log y ^ A := by
  have h1 := Chebyshev.psi_sub_theta_le hy.le
  have h2 := Chebyshev.theta_le_psi y
  have h3 := sqrt_mul_log_le y A hy hA
  rw [abs_of_nonneg (by linarith)]
  have e : 2 * (2 * (A + 1)) ^ (A + 1) * y / Real.log y ^ A =
      2 * ((2 * (A + 1)) ^ (A + 1) * y / Real.log y ^ A) := by ring
  rw [e]
  nlinarith

/-- **The Prime Number Theorem with log-power error from Siegel–Walfisz**, through `θ` at
`q = 1` (`theta_bound` of Brief 67), `|liAbel N − N| ⩽ 2 + 2 log N`, and
`ψ − θ ⩽ 2√y log y`. Conditional on Siegel–Walfisz, which is not proved here. -/
theorem pntLogPowerError_of_siegelWalfisz (h : siegelWalfisz_obligation) :
    pntLogPowerError := by
  intro A hA
  obtain ⟨C, hC⟩ := theta_nat_bound h A hA
  refine ⟨(|C| + 2 * (2 * (A + 1)) ^ (A + 1)) * 2 ^ A + A ^ A, fun y hy => ?_⟩
  set N := ⌊y⌋₊ with hNdef
  have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast hy)
  have hNy : (N : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hyN : y < N + 1 := Nat.lt_floor_add_one y
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hℓN : 0 < Real.log N := Real.log_pos hN1
  have hℓy : 0 < Real.log y := Real.log_pos (by linarith)
  have hPN := Real.rpow_pos_of_pos hℓN A
  have hPy := Real.rpow_pos_of_pos hℓy A
  -- log y ⩽ 2 log N
  have hlog2 : Real.log y ≤ 2 * Real.log N := by
    have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    have hNN : (N : ℝ) + 1 ≤ N * N := by nlinarith
    have hsq : y ≤ (N : ℝ) * N := by linarith
    have := Real.log_le_log (by linarith) hsq
    rw [Real.log_mul (by linarith) (by linarith)] at this
    linarith
  have hpow : Real.log y ^ A ≤ 2 ^ A * Real.log N ^ A := by
    rw [← Real.mul_rpow zero_le_two hℓN.le]
    exact Real.rpow_le_rpow hℓy.le hlog2 hA.le
  have hconv : ∀ D : ℝ, 0 ≤ D → D * N / Real.log N ^ A ≤ D * 2 ^ A * y / Real.log y ^ A := by
    intro D hD
    rw [div_le_div_iff₀ hPN hPy]
    have h0 : 0 ≤ D * N := mul_nonneg hD (by linarith)
    calc D * N * Real.log y ^ A ≤ D * N * (2 ^ A * Real.log N ^ A) :=
          mul_le_mul_of_nonneg_left hpow h0
      _ ≤ D * 2 ^ A * y * Real.log N ^ A := by
          have := mul_le_mul_of_nonneg_left hNy (mul_nonneg hD
            (mul_nonneg (Real.rpow_nonneg zero_le_two A) hPN.le))
          nlinarith
  have hpsiN : |Chebyshev.psi N - N| ≤
      (|C| + 2 * (2 * (A + 1)) ^ (A + 1)) * N / Real.log N ^ A := by
    have h1 := hC N hN2
    have h2 := abs_psi_sub_theta_le N A hN1 hA
    have h3 : C * N / Real.log N ^ A ≤ |C| * N / Real.log N ^ A :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith))
        hPN.le
    have e : (|C| + 2 * (2 * (A + 1)) ^ (A + 1)) * N / Real.log N ^ A =
        |C| * N / Real.log N ^ A + 2 * (2 * (A + 1)) ^ (A + 1) * N / Real.log N ^ A := by ring
    rw [e]
    calc |Chebyshev.psi N - N|
        ≤ |Chebyshev.psi N - Chebyshev.theta N| + |Chebyshev.theta N - N| := abs_sub_le _ _ _
      _ ≤ _ := by linarith
  have hfl : Chebyshev.psi y = Chebyshev.psi N := Chebyshev.psi_eq_psi_coe_floor y
  have hone := one_le_div_log_rpow y A (by linarith) hA
  have hD0 : 0 ≤ |C| + 2 * (2 * (A + 1)) ^ (A + 1) := by positivity
  have hc := hconv _ hD0
  have e2 : ((|C| + 2 * (2 * (A + 1)) ^ (A + 1)) * 2 ^ A + A ^ A) * y / Real.log y ^ A =
      (|C| + 2 * (2 * (A + 1)) ^ (A + 1)) * 2 ^ A * y / Real.log y ^ A +
        A ^ A * y / Real.log y ^ A := by ring
  rw [hfl, e2]
  calc |Chebyshev.psi N - y| ≤ |Chebyshev.psi N - N| + |(N : ℝ) - y| := abs_sub_le _ _ _
    _ ≤ _ := by
        have : |(N : ℝ) - y| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        linarith

/-- **The θ form** of `pntLogPowerError`: `|θ(y) − y| ⩽ C y/(log y)^A` for every `y ⩾ 2`. -/
theorem theta_form_of_pnt (h : pntLogPowerError) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 2 ≤ y → |Chebyshev.theta y - y| ≤ C * y / Real.log y ^ A := by
  obtain ⟨C, hC⟩ := h A hA
  refine ⟨|C| + 2 * (2 * (A + 1)) ^ (A + 1), by positivity, fun y hy => ?_⟩
  have hℓ : 0 < Real.log y := Real.log_pos (by linarith)
  have hPa := Real.rpow_pos_of_pos hℓ A
  have h1 := hC y hy
  have h2 := abs_psi_sub_theta_le y A (by linarith) hA
  have h3 : C * y / Real.log y ^ A ≤ |C| * y / Real.log y ^ A :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith))
      hPa.le
  have e : (|C| + 2 * (2 * (A + 1)) ^ (A + 1)) * y / Real.log y ^ A =
      |C| * y / Real.log y ^ A + 2 * (2 * (A + 1)) ^ (A + 1) * y / Real.log y ^ A := by ring
  rw [e]
  calc |Chebyshev.theta y - y|
      ≤ |Chebyshev.theta y - Chebyshev.psi y| + |Chebyshev.psi y - y| := abs_sub_le _ _ _
    _ ≤ _ := by rw [abs_sub_comm] at h2; linarith

end PNT


section Moebius

/-! ## The Möbius sum from the Prime Number Theorem with log-power error

The reviewer's induction (Brief 69 spec, appendix A2). With `M(x) = Σ_{n⩽x} μ(n)` and
`G = Λ − 1`, the identity `μ log = −μ ∗ Λ` and `μ ∗ 1 = δ` give
`Σ_{n⩽N} μ(n) log n = −Σ_{a⩽N} G(a) M(N/a) − 1`. The term `a = 1` is `+M(N)`. Splitting
the rest at `a ⩽ N^ε` and adding the log weight gives
`M(N)(log N − 1) = −Σ_{2⩽a⩽N^ε} G(a)M(N/a) − Σ_b μ(b) Σ_{N^ε<a⩽N/b} G(a) − 1 + I(N)`.
The second sum is small because `Σ_{a⩽t} G(a) = ψ(t) − t` is; the first carries the
inductive constant with a factor below `1/16`. -/

/-- `μ` as a complex-valued sequence. -/
def muC (n : ℕ) : ℂ := ((μ n : ℤ) : ℂ)

/-- `G = Λ − 1`, complex-valued. -/
def gL (a : ℕ) : ℂ := (Λ a : ℂ) - 1

theorem norm_muC_le (n : ℕ) : ‖muC n‖ ≤ tauK 1 n := by
  rcases Nat.eq_zero_or_pos n with (rfl | hn)
  · simp [muC]
  rw [tauK_one_apply hn.ne', muC, Complex.norm_intCast]
  exact_mod_cast abs_moebius_le_one

theorem norm_gL_le (a : ℕ) : ‖gL a‖ ≤ Λ a + 1 := by
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg, norm_one]

theorem gL_one : gL 1 = -1 := by simp [gL]

/-- `μ log = −Λ ∗ μ`, from `Σ_{d∣n} μ(d) log d = −Λ(n)` and `ζ ∗ μ = 1`. -/
theorem moebius_mul_log_eq :
    (μ : ArithmeticFunction ℝ).pmul log = -Λ * (μ : ArithmeticFunction ℝ) := by
  have h1 : (μ : ArithmeticFunction ℝ).pmul log * (ζ : ArithmeticFunction ℝ) = -Λ := by
    ext n
    rw [coe_mul_zeta_apply, neg_apply, ← sum_moebius_mul_log_eq]
    exact sum_congr rfl fun d _ => by rw [pmul_apply, log_apply]; simp
  calc (μ : ArithmeticFunction ℝ).pmul log
      = (μ : ArithmeticFunction ℝ).pmul log * ((ζ : ArithmeticFunction ℝ) * (μ : ArithmeticFunction ℝ)) := by
        rw [coe_zeta_mul_coe_moebius, mul_one]
    _ = -Λ * (μ : ArithmeticFunction ℝ) := by rw [← mul_assoc, h1]

/-- `Σ_{a⩽N} M(N/a) = 1` for `N ⩾ 1`, from `ζ ∗ μ = 1`. -/
theorem sum_moebius_partial_eq_one (N : ℕ) (hN : 1 ≤ N) :
    ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 (N / a), (μ b : ℝ) = 1 := by
  have h := sum_Ioc_mul_eq_sum_sum (ζ : ArithmeticFunction ℝ) (μ : ArithmeticFunction ℝ) N
  rw [coe_zeta_mul_coe_moebius] at h
  have hl : ∑ n ∈ Ioc 0 N, (1 : ArithmeticFunction ℝ) n = 1 := by
    rw [← sum_erase_add _ _ (mem_Ioc.mpr ⟨Nat.one_pos, hN⟩), one_one]
    rw [sum_eq_zero fun n hn => by
      rw [one_apply_ne (ne_of_mem_erase hn)], zero_add]
  rw [hl] at h
  rw [h]
  refine sum_congr rfl fun a ha => ?_
  rw [natCoe_apply, zeta_apply_ne (mem_Ioc.mp ha).1.ne', Nat.cast_one, one_mul]
  exact sum_congr rfl fun b _ => by simp

/-- **The identity**, real form: `Σ_{n⩽N} μ(n) log n = −Σ_{a⩽N} (Λ(a) − 1) M(N/a) − 1`. -/
theorem sum_moebius_mul_log_eq_real (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Ioc 0 N, (μ n : ℝ) * Real.log n =
      -∑ a ∈ Ioc 0 N, (Λ a - 1) * ∑ b ∈ Ioc 0 (N / a), (μ b : ℝ) - 1 := by
  have h1 : ∑ n ∈ Ioc 0 N, (μ n : ℝ) * Real.log n =
      ∑ n ∈ Ioc 0 N, ((μ : ArithmeticFunction ℝ).pmul log) n :=
    sum_congr rfl fun n _ => by rw [pmul_apply, log_apply]; simp
  rw [h1, moebius_mul_log_eq, sum_Ioc_mul_eq_sum_sum]
  simp only [neg_apply, neg_mul, sum_neg_distrib]
  have h2 := sum_moebius_partial_eq_one N hN
  simp only [sub_mul, one_mul, sum_sub_distrib, h2]
  simp

/-- **The identity**, complex form, in the notation of Brief 69. -/
theorem sum_muC_mul_log_eq (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Ioc 0 N, muC n * (Real.log n : ℂ) = -∑ a ∈ Ioc 0 N, gL a * psum muC (N / a) - 1 := by
  have h := congrArg (fun r : ℝ => (r : ℂ)) (sum_moebius_mul_log_eq_real N hN)
  push_cast at h
  simpa [muC, gL, psum] using h

/-- The range `2 ⩽ a ⩽ Y`, with `|G| ⩽ Λ + 1`. -/
theorem first_sum_mu_le (A' B L : ℝ) (hA' : 0 ≤ A') (hB : 0 ≤ B) (hL : 0 < L) (N Y : ℕ)
    (hY : 1 ≤ Y)
    (hlow : ∀ a ∈ Ioc 0 Y, 2 ≤ a → 2 ≤ N / a ∧ N / a < N ∧ L ≤ Real.log ((N / a : ℕ) : ℝ))
    (IH : ∀ m, 2 ≤ m → m < N → ‖psum muC m‖ ≤ B * m / Real.log m ^ A') :
    ‖∑ a ∈ Ioc 1 Y, gL a * psum muC (N / a)‖ ≤
      B * N * (2 * Real.log Y + (Real.log 4 + 5)) / L ^ A' := by
  have hLA : 0 < L ^ A' := Real.rpow_pos_of_pos hL A'
  have hc : 0 ≤ B * N / L ^ A' := div_nonneg (mul_nonneg hB (Nat.cast_nonneg N)) hLA.le
  have hterm : ∀ a ∈ Ioc 1 Y, ‖gL a * psum muC (N / a)‖ ≤
      B * N / L ^ A' * ((Λ a + 1) / a) := by
    intro a ha
    obtain ⟨ha1, haY⟩ := mem_Ioc.mp ha
    rw [norm_mul]
    obtain ⟨hNa2, hNaN, hLa⟩ := hlow a (mem_Ioc.mpr ⟨by omega, haY⟩) (by omega)
    have hlogpos : 0 < Real.log ((N / a : ℕ) : ℝ) := hL.trans_le hLa
    have hden : L ^ A' ≤ Real.log ((N / a : ℕ) : ℝ) ^ A' := Real.rpow_le_rpow hL.le hLa hA'
    have hcast : ((N / a : ℕ) : ℝ) ≤ (N : ℝ) / a := Nat.cast_div_le
    have hS : ‖psum muC (N / a)‖ ≤ B * ((N : ℝ) / a) / L ^ A' := by
      refine (IH _ hNa2 hNaN).trans ?_
      calc B * ((N / a : ℕ) : ℝ) / Real.log ((N / a : ℕ) : ℝ) ^ A'
          ≤ B * ((N : ℝ) / a) / Real.log ((N / a : ℕ) : ℝ) ^ A' :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcast hB)
              (Real.rpow_pos_of_pos hlogpos _).le
        _ ≤ B * ((N : ℝ) / a) / L ^ A' :=
            div_le_div_of_nonneg_left (mul_nonneg hB (by positivity)) hLA hden
    calc ‖gL a‖ * ‖psum muC (N / a)‖ ≤ (Λ a + 1) * (B * ((N : ℝ) / a) / L ^ A') :=
          mul_le_mul (norm_gL_le a) hS (norm_nonneg _) (by linarith [@vonMangoldt_nonneg a])
      _ = B * N / L ^ A' * ((Λ a + 1) / a) := by ring
  have hsub : ∑ a ∈ Ioc 1 Y, (Λ a + 1) / (a : ℝ) ≤ ∑ a ∈ Ioc 0 Y, (Λ a + 1) / (a : ℝ) :=
    sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_left (Nat.zero_le 1))
      fun a _ _ => div_nonneg (by linarith [@vonMangoldt_nonneg a]) (Nat.cast_nonneg a)
  have hsplit : ∑ a ∈ Ioc 0 Y, (Λ a + 1) / (a : ℝ) =
      ∑ a ∈ Ioc 0 Y, Λ a / a + ∑ a ∈ Ioc 0 Y, (1 : ℝ) / a := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun a _ => by ring
  have hV := sum_vonMangoldt_div_le Y hY
  have hH := sum_inv_Ioc_le Y
  refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans ?_)
  rw [← mul_sum]
  calc B * N / L ^ A' * ∑ a ∈ Ioc 1 Y, (Λ a + 1) / (a : ℝ)
      ≤ B * N / L ^ A' * (2 * Real.log Y + (Real.log 4 + 5)) := by
        refine mul_le_mul_of_nonneg_left ?_ hc
        linarith
    _ = B * N * (2 * Real.log Y + (Real.log 4 + 5)) / L ^ A' := by ring

/-- The parameter `ε = 1/(32·2^A)`. -/
def epsM (A : ℝ) : ℝ := 1 / (32 * (2 : ℝ) ^ A)

/-- The constant of the second sum, `4(2/ε)^A`. -/
def cM (A : ℝ) : ℝ := 4 * (2 / epsM A) ^ A

/-- The conditions on `N` the inductive step uses; all hold for large `N`. -/
def GoodScaleM (A : ℝ) (N : ℕ) : Prop :=
  4 ≤ (N : ℝ) ^ epsM A ∧ 128 * (2 : ℝ) ^ A ≤ Real.log N ∧
    8 * Real.log N ^ A ≤ Real.log 2 ^ A * Real.sqrt N ∧ Real.log N ^ A ≤ N

theorem epsM_pos (A : ℝ) : 0 < epsM A := by unfold epsM; positivity

theorem epsM_le (A : ℝ) (hA : 0 ≤ A) : epsM A ≤ 1 / 32 := by
  unfold epsM
  have : (1 : ℝ) ≤ 2 ^ A := Real.one_le_rpow (by norm_num) hA
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem epsM_mul (A : ℝ) : (2 : ℝ) ^ A * (2 * epsM A) = 1 / 16 := by
  unfold epsM
  have : (0 : ℝ) < 2 ^ A := by positivity
  field_simp
  ring

theorem cM_nonneg (A : ℝ) : 0 ≤ cM A := by
  unfold cM
  have := epsM_pos A
  positivity

theorem cM_mul (A : ℝ) : cM A * (epsM A / 2) ^ A = 4 := by
  unfold cM
  have hε := epsM_pos A
  rw [mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
  rw [show 2 / epsM A * (epsM A / 2) = 1 by field_simp, Real.one_rpow, mul_one]

/-- **The inductive step for the Möbius sum.** -/
theorem step_mu (A : ℝ) (hA : 0 < A) (M' : ℝ) (hM : 0 ≤ M')
    (hP : ∀ t : ℕ, 2 ≤ t → ‖∑ a ∈ Ioc 0 t, gL a‖ ≤ M' * t / Real.log t ^ A)
    (N : ℕ) (hgood : GoodScaleM A N) (B : ℝ) (hB : 4 * cM A * M' + 2 ≤ B)
    (IH : ∀ m, 2 ≤ m → m < N → ‖psum muC m‖ ≤ B * m / Real.log m ^ A) :
    ‖psum muC N‖ ≤ B * N / Real.log N ^ A := by
  obtain ⟨hN4, hG1, hG2, hG3⟩ := hgood
  have hε := epsM_pos A
  have hε32 := epsM_le A hA.le
  obtain ⟨hY2, hYN, hlogY, hlogY', hℓ1, hlow⟩ :=
    floor_rpow_facts (epsM A) hε (by linarith) N hN4
  generalize hYdef : ⌊(N : ℝ) ^ epsM A⌋₊ = Y at hY2 hYN hlogY hlogY' hlow
  have hℓ : 0 < Real.log N := by linarith
  have hN2 : 2 ≤ N := hY2.trans hYN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hB0 : 0 ≤ B := by
    have : 0 ≤ cM A * M' := mul_nonneg (cM_nonneg A) hM
    linarith
  have hT : (1 : ℝ) ≤ 2 ^ A := Real.one_le_rpow (by norm_num) hA.le
  have hPa : 0 < Real.log N ^ A := Real.rpow_pos_of_pos hℓ _
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL2 : 0 < Real.log 2 ^ A := Real.rpow_pos_of_pos hl2 _
  -- the identity
  have hsplit1 : ∑ a ∈ Ioc 0 Y, gL a * psum muC (N / a) =
      -psum muC N + ∑ a ∈ Ioc 1 Y, gL a * psum muC (N / a) := by
    rw [← sum_Ioc_consecutive _ (Nat.zero_le 1) (by omega : 1 ≤ Y)]
    rw [show Ioc 0 1 = {1} by rfl, sum_singleton, gL_one, Nat.div_one]
    ring
  have hid : psum muC N * ((Real.log N : ℂ) - 1) =
      -(∑ a ∈ Ioc 1 Y, gL a * psum muC (N / a)) -
        (∑ b ∈ Ioc 0 N, muC b * ∑ a ∈ Ioc Y (N / b), gL a) - 1 +
        ∑ m ∈ Ico 1 N, psum muC m * ((Real.log (m + 1 : ℕ) : ℂ) - Real.log m) := by
    have h := psum_mul_log_eq muC N
    rw [sum_muC_mul_log_eq N (by omega), sum_split_swap muC gL N Y hYN, hsplit1] at h
    linear_combination h
  have hnorm : ‖psum muC N‖ * (Real.log N - 1) ≤
      ‖∑ a ∈ Ioc 1 Y, gL a * psum muC (N / a)‖ +
      ‖∑ b ∈ Ioc 0 N, muC b * ∑ a ∈ Ioc Y (N / b), gL a‖ + 1 +
      ‖∑ m ∈ Ico 1 N, psum muC m * ((Real.log (m + 1 : ℕ) : ℂ) - Real.log m)‖ := by
    have h := congrArg norm hid
    rw [norm_mul, show ((Real.log N : ℂ) - 1) = ((Real.log N - 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h
    rw [h]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_sub_le _ _).trans (add_le_add ?_ (le_of_eq norm_one))
    refine (norm_sub_le _ _).trans (add_le_add (le_of_eq (norm_neg _)) le_rfl)
  -- the range 2 ⩽ a ⩽ Y
  have hLpos : 0 < (1 - 2 * epsM A) * Real.log N := by nlinarith
  have hfirst := first_sum_mu_le A B ((1 - 2 * epsM A) * Real.log N) hA.le hB0 hLpos N Y
    (by omega)
    (fun a ha _ => ⟨(hlow a ha).1, Nat.div_lt_self (by omega) (by omega), (hlow a ha).2⟩) IH
  have hLa : Real.log N ^ A ≤ 2 ^ A * ((1 - 2 * epsM A) * Real.log N) ^ A := by
    have h := Real.rpow_le_rpow (by linarith) (by nlinarith :
      Real.log N / 2 ≤ (1 - 2 * epsM A) * Real.log N) hA.le
    rw [Real.div_rpow hℓ.le zero_le_two, div_le_iff₀ (by positivity)] at h
    linarith
  have hLApos := Real.rpow_pos_of_pos hLpos A
  have hlog4 : Real.log 4 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlogY0 : 0 ≤ Real.log (Y : ℝ) := Real.log_natCast_nonneg Y
  have hA1 : ‖∑ a ∈ Ioc 1 Y, gL a * psum muC (N / a)‖ * Real.log N ^ A ≤
      B * N * (Real.log N / 16) + B * N * (7 * 2 ^ A) := by
    have hBN : 0 ≤ B * N := mul_nonneg hB0 hNpos.le
    calc ‖∑ a ∈ Ioc 1 Y, gL a * psum muC (N / a)‖ * Real.log N ^ A
        ≤ (B * N * (2 * Real.log Y + (Real.log 4 + 5)) /
            ((1 - 2 * epsM A) * Real.log N) ^ A) *
          (2 ^ A * ((1 - 2 * epsM A) * Real.log N) ^ A) :=
          mul_le_mul hfirst hLa hPa.le (div_nonneg (mul_nonneg hBN (by
            have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4); linarith)) hLApos.le)
      _ = B * N * (2 * Real.log Y + (Real.log 4 + 5)) * 2 ^ A := by
          field_simp
      _ ≤ B * N * (2 * (epsM A * Real.log N) + 7) * 2 ^ A := by
          gcongr
          linarith
      _ = B * N * (Real.log N * (2 ^ A * (2 * epsM A))) + B * N * (7 * 2 ^ A) := by ring
      _ = B * N * (Real.log N / 16) + B * N * (7 * 2 ^ A) := by rw [epsM_mul]; ring
  -- the range a > Y
  have hsecond := second_sum_le (G := gL) norm_muC_le le_rfl M' A hM hA.le hP N Y hY2
  have hA2 : ‖∑ b ∈ Ioc 0 N, muC b * ∑ a ∈ Ioc Y (N / b), gL a‖ * Real.log N ^ A ≤
      cM A * M' * N * Real.log N := by
    have hY1 : (1 : ℝ) < Y := by exact_mod_cast (by omega : 1 < Y)
    have hlY : 0 < Real.log (Y : ℝ) ^ A := Real.rpow_pos_of_pos (Real.log_pos hY1) A
    have hYA : (epsM A / 2) ^ A * Real.log N ^ A ≤ Real.log (Y : ℝ) ^ A := by
      rw [← Real.mul_rpow (by positivity) hℓ.le]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hA.le
    have hc := cM_mul A
    have hc0 : 0 ≤ cM A * M' * N * Real.log N :=
      mul_nonneg (mul_nonneg (mul_nonneg (cM_nonneg A) hM) hNpos.le) hℓ.le
    refine (mul_le_mul_of_nonneg_right hsecond hPa.le).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hlY, pow_one]
    have hMN : 0 ≤ M' * N := mul_nonneg hM hNpos.le
    calc 2 * M' * N * (1 + Real.log N) * Real.log N ^ A
        ≤ 2 * M' * N * (2 * Real.log N) * Real.log N ^ A := by
          gcongr
          linarith
      _ = cM A * M' * N * Real.log N * ((epsM A / 2) ^ A * Real.log N ^ A) := by
          linear_combination (-(M' * N * Real.log N * Real.log N ^ A)) * hc
      _ ≤ cM A * M' * N * Real.log N * Real.log (Y : ℝ) ^ A :=
          mul_le_mul_of_nonneg_left hYA hc0
  -- the integral term
  have hint := integral_term_le (norm_psum_one_le norm_muC_le) A B hB0 N IH
  have hsum := sum_inv_log_rpow_le A hA.le N hN2
  have hA3 : ‖∑ m ∈ Ico 1 N, psum muC m * ((Real.log (m + 1 : ℕ) : ℂ) - Real.log m)‖ *
      Real.log N ^ A ≤ N + B * (N / 8) + B * (2 ^ A * N) := by
    have hint' : ‖∑ m ∈ Ico 1 N, psum muC m * ((Real.log (m + 1 : ℕ) : ℂ) - Real.log m)‖ ≤
        1 + B * (Real.sqrt N / Real.log 2 ^ A + 2 ^ A * N / Real.log N ^ A) :=
      hint.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum hB0))
    have heq : (1 + B * (Real.sqrt N / Real.log 2 ^ A + 2 ^ A * N / Real.log N ^ A)) *
          Real.log N ^ A =
        Real.log N ^ A + B * (Real.sqrt N * Real.log N ^ A / Real.log 2 ^ A) +
          B * (2 ^ A * N) := by
      field_simp
      ring
    have hq : Real.sqrt N * Real.log N ^ A / Real.log 2 ^ A ≤ N / 8 := by
      rw [div_le_iff₀ hL2]
      have hs := Real.mul_self_sqrt hNpos.le
      have h := mul_le_mul_of_nonneg_left hG2 (Real.sqrt_nonneg (N : ℝ))
      nlinarith
    have hBq := mul_le_mul_of_nonneg_left hq hB0
    calc _ ≤ (1 + B * (Real.sqrt N / Real.log 2 ^ A + 2 ^ A * N / Real.log N ^ A)) *
          Real.log N ^ A := mul_le_mul_of_nonneg_right hint' hPa.le
      _ ≤ N + B * (N / 8) + B * (2 ^ A * N) := by
          rw [heq]
          linarith
  -- assembly
  have hX : ‖psum muC N‖ * (Real.log N - 1) * Real.log N ^ A ≤
      (B * N * (Real.log N / 16) + B * N * (7 * 2 ^ A)) + cM A * M' * N * Real.log N + N +
        (N + B * (N / 8) + B * (2 ^ A * N)) := by
    calc ‖psum muC N‖ * (Real.log N - 1) * Real.log N ^ A
        ≤ (‖∑ a ∈ Ioc 1 Y, gL a * psum muC (N / a)‖ +
            ‖∑ b ∈ Ioc 0 N, muC b * ∑ a ∈ Ioc Y (N / b), gL a‖ + 1 +
            ‖∑ m ∈ Ico 1 N, psum muC m * ((Real.log (m + 1 : ℕ) : ℂ) - Real.log m)‖) *
            Real.log N ^ A := mul_le_mul_of_nonneg_right hnorm hPa.le
      _ = ‖∑ a ∈ Ioc 1 Y, gL a * psum muC (N / a)‖ * Real.log N ^ A +
            ‖∑ b ∈ Ioc 0 N, muC b * ∑ a ∈ Ioc Y (N / b), gL a‖ * Real.log N ^ A +
            Real.log N ^ A +
            ‖∑ m ∈ Ico 1 N, psum muC m * ((Real.log (m + 1 : ℕ) : ℂ) - Real.log m)‖ *
              Real.log N ^ A := by ring
      _ ≤ _ := by linarith
  have hL128 : (128 : ℝ) ≤ Real.log N := by nlinarith
  have hNL := mul_le_mul_of_nonneg_left hL128 hNpos.le
  have hm1 := mul_le_mul_of_nonneg_left hG1 (mul_nonneg hB0 hNpos.le)
  have hm4 := mul_le_mul_of_nonneg_right hB (mul_nonneg hNpos.le hℓ.le)
  have hcm : 0 ≤ 4 * cM A * M' := mul_nonneg (mul_nonneg (by norm_num) (cM_nonneg A)) hM
  have hBN2 : 2 * (N : ℝ) ≤ B * N := mul_le_mul_of_nonneg_right (by linarith) hNpos.le
  have hT2 : B * N ≤ B * N * 2 ^ A := by
    have := mul_le_mul_of_nonneg_left hT (mul_nonneg hB0 hNpos.le)
    linarith
  have hfin : ‖psum muC N‖ * Real.log N ^ A * (Real.log N - 1) ≤ B * N * (Real.log N - 1) := by
    have e : ‖psum muC N‖ * (Real.log N - 1) * Real.log N ^ A =
        ‖psum muC N‖ * Real.log N ^ A * (Real.log N - 1) := by ring
    rw [← e]
    refine hX.trans ?_
    have e4 : (4 * cM A * M' + 2) * (N * Real.log N) =
        4 * (cM A * M' * N * Real.log N) + 2 * (N * Real.log N) := by ring
    have e1 : B * N * (128 * 2 ^ A) = 128 * (B * N * 2 ^ A) := by ring
    rw [e4] at hm4
    rw [e1] at hm1
    linarith
  rw [le_div_iff₀ hPa]
  exact le_of_mul_le_mul_right hfin (by linarith)


/-- **The threshold**: every condition of `GoodScaleM` holds for all large `N`. -/
theorem eventually_goodScaleM (A : ℝ) :
    ∀ᶠ N : ℕ in Filter.atTop, GoodScaleM A N := by
  have hε := epsM_pos A
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc : 0 < Real.log 2 ^ A / 8 := by positivity
  have h1 : ∀ᶠ x : ℝ in Filter.atTop, 4 ≤ x ^ epsM A :=
    (tendsto_rpow_atTop hε).eventually_ge_atTop 4
  have h2 : ∀ᶠ x : ℝ in Filter.atTop, 128 * (2 : ℝ) ^ A ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  have h3 := (isLittleO_log_rpow_rpow_atTop A (by norm_num : (0 : ℝ) < 1 / 2)).bound hc
  have h4 := (isLittleO_log_rpow_rpow_atTop A zero_lt_one).bound zero_lt_one
  have h5 : ∀ᶠ x : ℝ in Filter.atTop, 1 ≤ x := Filter.eventually_ge_atTop 1
  have hall : ∀ᶠ x : ℝ in Filter.atTop, 4 ≤ x ^ epsM A ∧ 128 * (2 : ℝ) ^ A ≤ Real.log x ∧
      8 * Real.log x ^ A ≤ Real.log 2 ^ A * Real.sqrt x ∧ Real.log x ^ A ≤ x := by
    filter_upwards [h1, h2, h3, h4, h5] with x hx1 hx2 hx3 hx4 hx5
    have hlx : 0 ≤ Real.log x := Real.log_nonneg hx5
    have hx0 : 0 ≤ x := by linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlx _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)] at hx3
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlx _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)] at hx4
    refine ⟨hx1, hx2, ?_, ?_⟩
    · rw [Real.sqrt_eq_rpow]
      linarith
    · simpa using hx4
  exact (tendsto_natCast_atTop_atTop.eventually hall).mono fun N hN => hN

/-- `Σ_{a⩽t} (Λ(a) − 1) = ψ(t) − t` for natural `t`. -/
theorem sum_gL_eq (t : ℕ) :
    ∑ a ∈ Ioc 0 t, gL a = ((Chebyshev.psi t - t : ℝ) : ℂ) := by
  simp only [gL, sum_sub_distrib, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, mul_one]
  rw [Chebyshev.psi, Nat.floor_natCast]
  push_cast
  ring

/-- **The Möbius sum bound**, sequence form: `‖M(N)‖ ⩽ (4 cM M′ + 2 + B₀) N/(log N)^A` for
every `N ⩾ 2`, given `|ψ(t) − t| ⩽ M′ t/(log t)^A`. -/
theorem muC_sum_bound (A : ℝ) (hA : 0 < A) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ M' : ℝ, 0 ≤ M' →
      (∀ t : ℕ, 2 ≤ t → ‖∑ a ∈ Ioc 0 t, gL a‖ ≤ M' * t / Real.log t ^ A) →
      ∀ N : ℕ, 2 ≤ N → ‖psum muC N‖ ≤ (4 * cM A * M' + 2 + B₀) * N / Real.log N ^ A := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (eventually_goodScaleM A)
  have hl1 : 0 < Real.log (max N₀ 2 : ℕ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < max N₀ 2))
  refine ⟨Real.log (max N₀ 2 : ℕ) ^ A, Real.rpow_nonneg hl1.le _, ?_⟩
  intro M' hM hP N hN
  have hcm : 0 ≤ 4 * cM A * M' := mul_nonneg (mul_nonneg (by norm_num) (cM_nonneg A)) hM
  have hB₀ := Real.rpow_nonneg hl1.le A
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  by_cases hNN : N < max N₀ 2
  · have hℓ : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hℓ₁ : Real.log N ≤ Real.log (max N₀ 2 : ℕ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) (by exact_mod_cast hNN.le)
    have hPa := Real.rpow_pos_of_pos hℓ A
    rw [le_div_iff₀ hPa]
    have htriv : ‖psum muC N‖ ≤ N := by
      have := norm_psum_le_trivial norm_muC_le le_rfl N
      simpa using this
    have hpow : Real.log N ^ A ≤ Real.log (max N₀ 2 : ℕ) ^ A := Real.rpow_le_rpow hℓ.le hℓ₁ hA.le
    have h0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h1 := mul_le_mul htriv hpow hPa.le h0
    nlinarith
  · rw [not_lt] at hNN
    refine step_mu A hA M' hM hP N (hN₀ N (le_trans (le_max_left _ _) hNN)) _ ?_
      fun m hm2 hmN => ih m hmN hm2
    linarith

/-- **The Möbius sum from the Prime Number Theorem with log-power error**:
`|Σ_{n⩽x} μ(n)| ⩽ B x/(log x)^A` for every natural `x ⩾ 2`. By the reviewer's induction
(Brief 69 spec, appendix A2) from `μ log = −μ ∗ (Λ − 1) − δ`. Conditional on
`pntLogPowerError`, a hypothesis about primes; not unconditional. -/
theorem moebius_sum_le_of_pnt (h : pntLogPowerError) :
    ∀ A : ℝ, 0 < A → ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℕ, 2 ≤ x →
      |∑ n ∈ Finset.Icc 1 x, (ArithmeticFunction.moebius n : ℝ)| ≤ B * x / Real.log x ^ A := by
  intro A hA
  obtain ⟨C, hC⟩ := h A hA
  obtain ⟨B₀, hB₀, hM⟩ := muC_sum_bound A hA
  have hcm : 0 ≤ 4 * cM A * |C| := mul_nonneg (mul_nonneg (by norm_num) (cM_nonneg A)) (abs_nonneg C)
  refine ⟨4 * cM A * |C| + 2 + B₀, by linarith, fun x hx => ?_⟩
  have hP : ∀ t : ℕ, 2 ≤ t → ‖∑ a ∈ Ioc 0 t, gL a‖ ≤ |C| * t / Real.log t ^ A := by
    intro t ht
    have hℓ : 0 < Real.log t := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
    rw [sum_gL_eq, Complex.norm_real, Real.norm_eq_abs]
    refine (hC t (by exact_mod_cast ht)).trans (div_le_div_of_nonneg_right ?_
      (Real.rpow_pos_of_pos hℓ A).le)
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (Nat.cast_nonneg t)
  have hb := hM |C| (abs_nonneg C) hP x hx
  have he : psum muC x = ((∑ n ∈ Finset.Icc 1 x, (ArithmeticFunction.moebius n : ℝ) : ℝ) : ℂ) := by
    rw [psum, Ioc_zero_eq_Icc]
    push_cast
    rfl
  rw [he, Complex.norm_real, Real.norm_eq_abs] at hb
  exact hb

end Moebius


section KappaNegOne

/-! ## Exercise 14.9 at `κ = −1`: `f = μ ∗ g` with `g = f ∗ 1`

For multiplicative `f` with `|f| ⩽ 1` satisfying (13.1) at `κ = −1`, the function
`g = f ∗ 1` has `|g| ⩽ τ₂` and `g(p) = f(p) + 1`, so `Σ_{p⩽x} g(p) log p` is the sum of
`Σ f(p) log p + x` and `θ(x) − x`, both small for `x ⩾ Q` (the second by the Prime Number
Theorem with log-power error). Exercise 14.8 at `k = 2` bounds the partial sums of `g`, and
`Σ_{n⩽x} f(n) = Σ_{ab⩽x} μ(a) g(b)` is split at `a ⩽ x^{1/4}`. -/

/-- `g = f ∗ 1`. -/
def gF (f : ArithmeticFunction ℂ) : ArithmeticFunction ℂ := f * (ζ : ArithmeticFunction ℂ)

theorem gF_isMultiplicative {f : ArithmeticFunction ℂ} (hf : f.IsMultiplicative) :
    (gF f).IsMultiplicative :=
  hf.mul isMultiplicative_zeta.natCast

theorem gF_apply (f : ArithmeticFunction ℂ) (n : ℕ) : gF f n = ∑ d ∈ n.divisors, f d :=
  coe_mul_zeta_apply

theorem norm_gF_le (f : ArithmeticFunction ℂ) (hf1 : ∀ n : ℕ, ‖f n‖ ≤ 1) (n : ℕ) :
    ‖gF f n‖ ≤ tauK 2 n := by
  rw [gF_apply, tauK_two_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ d ∈ n.divisors, ‖f d‖ ≤ ∑ d ∈ n.divisors, (1 : ℝ) := sum_le_sum fun d _ => hf1 d
    _ = n.divisors.card := by simp

theorem gF_prime (f : ArithmeticFunction ℂ) (hf : f.IsMultiplicative) {p : ℕ} (hp : p.Prime) :
    gF f p = f p + 1 := by
  rw [gF_apply, Nat.Prime.divisors hp, sum_pair hp.one_lt.ne, hf.map_one]
  ring

/-- `μ ∗ g = f`. -/
theorem moebius_mul_gF (f : ArithmeticFunction ℂ) : (μ : ArithmeticFunction ℂ) * gF f = f := by
  unfold gF
  rw [← mul_assoc, mul_comm (μ : ArithmeticFunction ℂ) f, mul_assoc,
    coe_moebius_mul_coe_zeta, mul_one]

theorem theta_eq_sum_Icc_one (x : ℝ) :
    Chebyshev.theta x = ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log p := by
  rw [Chebyshev.theta_eq_sum_Icc]
  refine sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨-, h⟩, hp⟩
    exact ⟨⟨hp.one_lt.le, h⟩, hp⟩
  · rintro ⟨⟨-, h⟩, hp⟩
    exact ⟨⟨Nat.zero_le _, h⟩, hp⟩

/-- `Σ_{p⩽x} g(p) log p = Σ_{p⩽x} f(p) log p + θ(x)`. -/
theorem prime_sum_gF_eq (f : ArithmeticFunction ℂ) (hf : f.IsMultiplicative) (x : ℝ) :
    ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, gF f p * (Real.log p : ℂ) =
      ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, f p * (Real.log p : ℂ) +
        (Chebyshev.theta x : ℂ) := by
  rw [theta_eq_sum_Icc_one, Complex.ofReal_sum, ← sum_add_distrib]
  exact sum_congr rfl fun p hp => by rw [gF_prime f hf (mem_filter.mp hp).2]; ring

/-- **The prime-sum hypothesis for `g`**, for every `x ⩾ 2`, with
`M_g = |C(A)| + C_θ + 2(log 4)(log Q)^A`: from (13.1) at `κ = −1` and the θ form of the
Prime Number Theorem for `x ⩾ Q`, and from `2θ(x) ⩽ 2(log 4)x` below `Q`. -/
theorem prime_sum_gF_le (f : ArithmeticFunction ℂ) (hf : f.IsMultiplicative)
    (hf1 : ∀ n : ℕ, ‖f n‖ ≤ 1) (A : ℝ) (hA : 0 < A) (Cθ : ℝ) (hCθ : 0 ≤ Cθ)
    (hθ : ∀ y : ℝ, 2 ≤ y → |Chebyshev.theta y - y| ≤ Cθ * y / Real.log y ^ A)
    (Q CA : ℝ) (hQ : 2 ≤ Q)
    (hpr : ∀ x : ℝ, Q ≤ x →
      ‖∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, f p * (Real.log p : ℂ) -
          ((-1 : ℤ) : ℂ) * (x : ℂ)‖ ≤ CA * x / Real.log x ^ A) :
    ∀ x : ℝ, 2 ≤ x →
      ‖∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, gF f p * (Real.log p : ℂ)‖ ≤
        (|CA| + Cθ + 2 * Real.log 4 * Real.log Q ^ A) * x / Real.log x ^ A := by
  intro x hx
  have hx0 : 0 ≤ x := by linarith
  have hℓ : 0 < Real.log x := Real.log_pos (by linarith)
  have hPa := Real.rpow_pos_of_pos hℓ A
  have hlQ : 0 < Real.log Q := Real.log_pos (by linarith)
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hQA := Real.rpow_nonneg hlQ.le A
  rw [prime_sum_gF_eq f hf x]
  by_cases hxQ : Q ≤ x
  · have e : ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, f p * (Real.log p : ℂ) +
        (Chebyshev.theta x : ℂ) =
        (∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, f p * (Real.log p : ℂ) -
          ((-1 : ℤ) : ℂ) * (x : ℂ)) + ((Chebyshev.theta x - x : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e]
    have h1 := hpr x hxQ
    have h2 := hθ x hx
    have h1' : CA * x / Real.log x ^ A ≤ |CA| * x / Real.log x ^ A :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self CA) hx0) hPa.le
    have h3 : 0 ≤ 2 * Real.log 4 * Real.log Q ^ A * x / Real.log x ^ A := by positivity
    have e2 : (|CA| + Cθ + 2 * Real.log 4 * Real.log Q ^ A) * x / Real.log x ^ A =
        |CA| * x / Real.log x ^ A + Cθ * x / Real.log x ^ A +
          2 * Real.log 4 * Real.log Q ^ A * x / Real.log x ^ A := by ring
    rw [e2]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith
  · rw [not_le] at hxQ
    have h1 := MeanValueElementary.norm_prime_sum_le_log4 f hf1 x hx0
    have h2 := Chebyshev.theta_le_log4_mul_x hx0
    have h0 := Chebyshev.theta_nonneg x
    have hb : ‖∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, f p * (Real.log p : ℂ) +
        (Chebyshev.theta x : ℂ)‖ ≤ 2 * Real.log 4 * x := by
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg h0]
      linarith
    have hyy : Real.log x ^ A ≤ Real.log Q ^ A :=
      Real.rpow_le_rpow hℓ.le (Real.log_le_log (by linarith) hxQ.le) hA.le
    refine hb.trans ?_
    rw [le_div_iff₀ hPa]
    have h4 : 2 * Real.log 4 * x * Real.log x ^ A ≤ 2 * Real.log 4 * x * Real.log Q ^ A :=
      mul_le_mul_of_nonneg_left hyy (by positivity)
    have h5 : 0 ≤ (|CA| + Cθ) * x := mul_nonneg (by positivity) hx0
    nlinarith

theorem psum_muC_eq (t : ℕ) :
    psum muC t = ((∑ n ∈ Finset.Icc 1 t, (ArithmeticFunction.moebius n : ℝ) : ℝ) : ℂ) := by
  rw [psum, Ioc_zero_eq_Icc]
  push_cast
  rfl

/-- `Σ_{n⩽N} f(n) = Σ_{a⩽N} μ(a) Σ_{b⩽N/a} g(b)`. -/
theorem sum_f_eq_conv (f : ArithmeticFunction ℂ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, f n = ∑ a ∈ Ioc 0 N, muC a * psum (gF f) (N / a) := by
  rw [← Ioc_zero_eq_Icc, show (∑ n ∈ Ioc 0 N, f n) =
    ∑ n ∈ Ioc 0 N, ((μ : ArithmeticFunction ℂ) * gF f) n by rw [moebius_mul_gF],
    sum_Ioc_mul_eq_sum_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [intCoe_apply]
  rfl

/-- **The hyperbola bound**: `|Σ_{n⩽N} f(n)| ⩽ (2^A C_g + 8·8^A B_μ + (log 256)^{A−2})
N/(log N)^{A−2}` for every `N ⩾ 2`, from the partial sums of `g` (exponent `A − 1`) and of
`μ` (exponent `A`), split at `a ⩽ N^{1/4}`. -/
theorem sum_f_hyperbola_le (f : ArithmeticFunction ℂ) (hf1 : ∀ n : ℕ, ‖f n‖ ≤ 1)
    (A : ℝ) (hA : 2 ≤ A) (Cg Bμ : ℝ) (hCg : 0 ≤ Cg) (hBμ : 0 ≤ Bμ)
    (hg : ∀ y : ℕ, 2 ≤ y → ‖∑ n ∈ Icc 1 y, gF f n‖ ≤ Cg * y / Real.log y ^ (A - 1))
    (hmu : ∀ t : ℕ, 2 ≤ t → ‖∑ a ∈ Ioc 0 t, muC a‖ ≤ Bμ * t / Real.log t ^ A) :
    ∀ N : ℕ, 2 ≤ N → ‖∑ n ∈ Icc 1 N, f n‖ ≤
      (2 ^ A * Cg + 8 * 8 ^ A * Bμ + Real.log 256 ^ (A - 2)) * N / Real.log N ^ (A - 2) := by
  intro N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hℓ : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hP2 := Real.rpow_pos_of_pos hℓ (A - 2)
  have hl256 : 0 < Real.log 256 := Real.log_pos (by norm_num)
  have hD256 := Real.rpow_nonneg hl256.le (A - 2)
  have h8 : (0 : ℝ) ≤ 8 * 8 ^ A * Bμ := by positivity
  have h2A : (0 : ℝ) ≤ 2 ^ A * Cg := by positivity
  rw [le_div_iff₀ hP2]
  by_cases h4 : 4 ≤ (N : ℝ) ^ (1 / 4 : ℝ)
  · obtain ⟨hY2, hYN, hlogY, hlogY', hℓ1, hlow⟩ :=
      floor_rpow_facts (1 / 4) (by norm_num) le_rfl N h4
    generalize hYdef : ⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊ = Y at hY2 hYN hlogY hlogY' hlow
    rw [sum_f_eq_conv, sum_split_swap (gF f) muC N Y hYN]
    -- the range a ⩽ Y
    have hfirst : ‖∑ a ∈ Ioc 0 Y, muC a * psum (gF f) (N / a)‖ * Real.log N ^ (A - 2) ≤
        2 ^ A * Cg * N := by
      have hLh : 0 < Real.log N / 2 := by linarith
      have hterm : ∀ a ∈ Ioc 0 Y, ‖muC a * psum (gF f) (N / a)‖ ≤
          Cg * 2 ^ (A - 1) * N / Real.log N ^ (A - 1) * (1 / a) := by
        intro a ha
        obtain ⟨hNa2, hlNa⟩ := hlow a ha
        have ha0 : (0 : ℝ) < a := by exact_mod_cast (mem_Ioc.mp ha).1
        have hlNa' : Real.log N / 2 ≤ Real.log ((N / a : ℕ) : ℝ) := by linarith
        have hlpos : 0 < Real.log ((N / a : ℕ) : ℝ) := hLh.trans_le hlNa'
        have hcast : ((N / a : ℕ) : ℝ) ≤ (N : ℝ) / a := Nat.cast_div_le
        have hmuA : ‖muC a‖ ≤ 1 := by
          have := norm_muC_le a
          rwa [tauK_one_apply (mem_Ioc.mp ha).1.ne'] at this
        have hS : ‖psum (gF f) (N / a)‖ ≤ Cg * ((N : ℝ) / a) / (Real.log N / 2) ^ (A - 1) := by
          rw [psum, Ioc_zero_eq_Icc]
          refine (hg _ hNa2).trans ?_
          calc Cg * ((N / a : ℕ) : ℝ) / Real.log ((N / a : ℕ) : ℝ) ^ (A - 1)
              ≤ Cg * ((N : ℝ) / a) / Real.log ((N / a : ℕ) : ℝ) ^ (A - 1) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcast hCg)
                  (Real.rpow_pos_of_pos hlpos _).le
            _ ≤ Cg * ((N : ℝ) / a) / (Real.log N / 2) ^ (A - 1) :=
                div_le_div_of_nonneg_left (mul_nonneg hCg (by positivity))
                  (Real.rpow_pos_of_pos hLh _) (Real.rpow_le_rpow hLh.le hlNa' (by linarith))
        rw [norm_mul]
        calc ‖muC a‖ * ‖psum (gF f) (N / a)‖
            ≤ 1 * (Cg * ((N : ℝ) / a) / (Real.log N / 2) ^ (A - 1)) :=
              mul_le_mul hmuA hS (norm_nonneg _) zero_le_one
          _ = Cg * 2 ^ (A - 1) * N / Real.log N ^ (A - 1) * (1 / a) := by
              rw [Real.div_rpow hℓ.le zero_le_two]
              field_simp
      have hharm := sum_inv_Ioc_le Y
      have hlY : 1 + Real.log Y ≤ 2 * Real.log N := by linarith
      have hc0 : 0 ≤ Cg * 2 ^ (A - 1) * N / Real.log N ^ (A - 1) := by positivity
      have hsum : ‖∑ a ∈ Ioc 0 Y, muC a * psum (gF f) (N / a)‖ ≤
          Cg * 2 ^ (A - 1) * N / Real.log N ^ (A - 1) * (2 * Real.log N) := by
        refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans ?_)
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hharm.trans hlY) hc0
      have hsplit : Real.log N ^ (A - 1) = Real.log N ^ (A - 2) * Real.log N := by
        rw [show A - 1 = (A - 2) + 1 by ring, Real.rpow_add_one hℓ.ne']
      have h2 : (2 : ℝ) ^ A = 2 ^ (A - 1) * 2 := by
        rw [show A = (A - 1) + 1 by ring, Real.rpow_add_one two_ne_zero]; ring_nf
      calc ‖∑ a ∈ Ioc 0 Y, muC a * psum (gF f) (N / a)‖ * Real.log N ^ (A - 2)
          ≤ Cg * 2 ^ (A - 1) * N / Real.log N ^ (A - 1) * (2 * Real.log N) *
              Real.log N ^ (A - 2) := mul_le_mul_of_nonneg_right hsum hP2.le
        _ = 2 ^ A * Cg * N := by
            rw [hsplit, h2]
            field_simp
    -- the range a > Y
    have hsecond := second_sum_le (F := gF f) (G := muC) (k := 2) (norm_gF_le f hf1)
      (by norm_num) Bμ A hBμ (by linarith) hmu N Y hY2
    have hsec : ‖∑ b ∈ Ioc 0 N, gF f b * ∑ a ∈ Ioc Y (N / b), muC a‖ * Real.log N ^ (A - 2) ≤
        8 * 8 ^ A * Bμ * N := by
      have hY1 : (1 : ℝ) < Y := by exact_mod_cast (by omega : 1 < Y)
      have hlY : 0 < Real.log (Y : ℝ) ^ A := Real.rpow_pos_of_pos (Real.log_pos hY1) A
      have hYA : (Real.log N / 8) ^ A ≤ Real.log (Y : ℝ) ^ A :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
      have hsplit : Real.log N ^ A = Real.log N ^ (A - 2) * Real.log N ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hℓ]
        norm_num
      have h8A : (Real.log N / 8) ^ A * 8 ^ A = Real.log N ^ A := by
        rw [← Real.mul_rpow (by positivity) (by norm_num)]
        congr 1
        ring
      have h1L : (1 + Real.log N) ^ 2 ≤ 4 * Real.log N ^ 2 := by nlinarith
      refine (mul_le_mul_of_nonneg_right hsecond hP2.le).trans ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ hlY]
      have hBN : 0 ≤ 2 * Bμ * N := by positivity
      calc 2 * Bμ * N * (1 + Real.log N) ^ 2 * Real.log N ^ (A - 2)
          ≤ 2 * Bμ * N * (4 * Real.log N ^ 2) * Real.log N ^ (A - 2) := by
            gcongr
        _ = 8 * Bμ * N * Real.log N ^ A := by rw [hsplit]; ring
        _ = 8 * 8 ^ A * Bμ * N * (Real.log N / 8) ^ A := by rw [← h8A]; ring
        _ ≤ 8 * 8 ^ A * Bμ * N * Real.log (Y : ℝ) ^ A :=
            mul_le_mul_of_nonneg_left hYA (by positivity)
    have hX := mul_le_mul_of_nonneg_right (norm_add_le
      (∑ a ∈ Ioc 0 Y, muC a * psum (gF f) (N / a))
      (∑ b ∈ Ioc 0 N, gF f b * ∑ a ∈ Ioc Y (N / b), muC a)) hP2.le
    rw [add_mul] at hX
    have := mul_le_mul_of_nonneg_right hD256 hNpos.le
    nlinarith
  · rw [not_le] at h4
    have hN256 : (N : ℝ) < 256 := by
      have h := pow_lt_pow_left₀ h4 (Real.rpow_nonneg hNpos.le _) (by norm_num : (4 : ℕ) ≠ 0)
      have e : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = N := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
        norm_num
      rw [e] at h
      norm_num at h
      exact_mod_cast h
    have hpow : Real.log N ^ (A - 2) ≤ Real.log 256 ^ (A - 2) :=
      Real.rpow_le_rpow hℓ.le (Real.log_le_log hNpos hN256.le) (by linarith)
    have htriv : ‖∑ n ∈ Icc 1 N, f n‖ ≤ N := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ n ∈ Icc 1 N, ‖f n‖ ≤ ∑ n ∈ Icc 1 N, (1 : ℝ) := sum_le_sum fun n _ => hf1 n
        _ = N := by simp
    have h1 := mul_le_mul htriv hpow hP2.le hNpos.le
    nlinarith


/-- **Trading `(log Q)^A` for powers of `log x`.** With `A = J + 4 + 3/ε` and
`(log Q)^{1+ε} ⩽ log x`: `(log Q)^A/(log x)^{A−2} ⩽ (log Q)^{J+1}/(log x)^{J+2}`. -/
theorem logQ_trade (ε : ℝ) (hε : 0 < ε) (J : ℕ) (Q L : ℝ) (hQ : 2 ≤ Q) (hL : 0 < L)
    (hQL : Real.log Q ^ (1 + ε) ≤ L) :
    Real.log Q ^ ((J : ℝ) + 4 + 3 / ε) / L ^ ((J : ℝ) + 4 + 3 / ε - 2) ≤
      Real.log Q ^ (J + 1) / L ^ ((J : ℝ) + 2) := by
  have hlQ : 0 < Real.log Q := Real.log_pos (by linarith)
  have he1 : Real.log Q ^ ((J : ℝ) + 4 + 3 / ε) =
      Real.log Q ^ (J + 1) * Real.log Q ^ (3 + 3 / ε) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hlQ]
    congr 1
    push_cast
    ring
  have he2 : L ^ ((J : ℝ) + 4 + 3 / ε - 2) = L ^ ((J : ℝ) + 2) * L ^ (3 / ε) := by
    rw [← Real.rpow_add hL]
    congr 1
    ring
  have he3 : Real.log Q ^ (3 + 3 / ε) = (Real.log Q ^ (1 + ε)) ^ (3 / ε) := by
    rw [← Real.rpow_mul hlQ.le]
    congr 1
    field_simp
    ring
  have hle : Real.log Q ^ (3 + 3 / ε) ≤ L ^ (3 / ε) := by
    rw [he3]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hlQ.le _) hQL (by positivity)
  have hP1 := Real.rpow_pos_of_pos hL ((J : ℝ) + 2)
  have hP2 := Real.rpow_pos_of_pos hL (3 / ε)
  rw [he1, he2, div_le_div_iff₀ (mul_pos hP1 hP2) hP1]
  have h0 : 0 ≤ Real.log Q ^ (J + 1) := pow_nonneg hlQ.le _
  calc Real.log Q ^ (J + 1) * Real.log Q ^ (3 + 3 / ε) * L ^ ((J : ℝ) + 2)
      ≤ Real.log Q ^ (J + 1) * L ^ (3 / ε) * L ^ ((J : ℝ) + 2) := by
        gcongr
    _ = Real.log Q ^ (J + 1) * (L ^ ((J : ℝ) + 2) * L ^ (3 / ε)) := by ring

/-- **The case `κ = −1` of Theorem 13.2** from the Prime Number Theorem with log-power error
(Exercise 14.9 at `κ = −1`, through `f = μ ∗ g`, `g = f ∗ 1`). `K` depends only on `ε`, `J`
and `C` (given the hypothesis), uniformly in `f` and `Q`. Conditional on
`pntLogPowerError`, a hypothesis about primes. -/
theorem theorem13_2_case_neg_one_of_pnt (h : pntLogPowerError) : theorem13_2_case (-1) := by
  intro ε J C hε hJ
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = (J : ℝ) + 4 + 3 / ε := ⟨_, rfl⟩
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have h3ε : 0 < 3 / ε := by positivity
  have hA2 : 2 ≤ A := by rw [hAdef]; linarith
  have hA0 : 0 < A := by linarith
  obtain ⟨c₁, c₂, hc₁, hc₂, hex⟩ :=
    exercise14_8_linear 2 (Or.inr rfl) A (by push_cast; linarith)
  obtain ⟨Cθ, hCθ, hθ⟩ := theta_form_of_pnt h A hA0
  obtain ⟨Bμ, hBμ, hmu⟩ := moebius_sum_le_of_pnt h A hA0
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl₀ : 0 < Real.log 2 ^ (J + 1) := pow_pos hl2 _
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  obtain ⟨D₁, hD₁⟩ : ∃ D : ℝ, D = 2 ^ A * (c₁ * (|C A| + Cθ) + c₂) + 8 * 8 ^ A * Bμ +
      Real.log 256 ^ (A - 2) := ⟨_, rfl⟩
  obtain ⟨D₂, hD₂⟩ : ∃ D : ℝ, D = 2 ^ A * (c₁ * (2 * Real.log 4)) := ⟨_, rfl⟩
  have hD₁0 : 0 ≤ D₁ := by
    rw [hD₁]
    have : 0 ≤ Real.log 256 ^ (A - 2) := Real.rpow_nonneg (Real.log_nonneg (by norm_num)) _
    positivity
  have hD₂0 : 0 ≤ D₂ := by rw [hD₂]; positivity
  refine ⟨(D₁ + 1) / Real.log 2 ^ (J + 1) + D₂, ?_⟩
  intro f Q hf hQ hf1 hpr x hx
  have hlQ2 : Real.log 2 ≤ Real.log Q := Real.log_le_log two_pos hQ
  have hlQ : 0 < Real.log Q := hl2.trans_le hlQ2
  -- x ⩾ 2 and (log Q)^{1+ε} ⩽ log x
  have hx0 : (0 : ℝ) < x := (Real.exp_pos _).trans_le hx
  have hx2 : 2 ≤ x := by
    have hpos : 0 < Real.log Q ^ (1 + ε) := Real.rpow_pos_of_pos hlQ _
    have h1 : (1 : ℝ) < x := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr hpos) hx
    have : 1 < x := by exact_mod_cast h1
    omega
  have hQL : Real.log Q ^ (1 + ε) ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx
  have hℓ : 0 < Real.log x := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  -- the partial sums of g
  have hMg : 0 ≤ |C A| + Cθ + 2 * Real.log 4 * Real.log Q ^ A := by
    have := Real.rpow_nonneg hlQ.le A
    positivity
  have hpg := prime_sum_gF_le f hf hf1 A hA0 Cθ hCθ hθ Q (C A) hQ (hpr A hA0)
  have hgb := hex (gF f) _ (gF_isMultiplicative hf) hMg (norm_gF_le f hf1) hpg
  have hg : ∀ y : ℕ, 2 ≤ y → ‖∑ n ∈ Icc 1 y, gF f n‖ ≤
      (c₁ * (|C A| + Cθ + 2 * Real.log 4 * Real.log Q ^ A) + c₂) * y /
        Real.log y ^ (A - 1) := by
    intro y hy
    have := hgb y hy
    rwa [show A - ((2 : ℕ) : ℝ) + 1 = A - 1 by push_cast; ring] at this
  have hmu' : ∀ t : ℕ, 2 ≤ t → ‖∑ a ∈ Ioc 0 t, muC a‖ ≤ Bμ * t / Real.log t ^ A := by
    intro t ht
    have e : ∑ a ∈ Ioc 0 t, muC a = psum muC t := rfl
    rw [e, psum_muC_eq, Complex.norm_real, Real.norm_eq_abs]
    exact hmu t ht
  have hb := sum_f_hyperbola_le f hf1 A hA2 _ Bμ (by positivity) hBμ hg hmu' x hx2
  have hconst : 2 ^ A * (c₁ * (|C A| + Cθ + 2 * Real.log 4 * Real.log Q ^ A) + c₂) +
      8 * 8 ^ A * Bμ + Real.log 256 ^ (A - 2) = D₁ + D₂ * Real.log Q ^ A := by
    rw [hD₁, hD₂]
    ring
  rw [hconst] at hb
  rw [show ((J : ℝ) + 1 - ((-1 : ℤ) : ℝ)) = (J : ℝ) + 2 by push_cast; ring]
  have hxr : (0 : ℝ) ≤ x := hx0.le
  have hLQ : Real.log 2 ^ (J + 1) ≤ Real.log Q ^ (J + 1) := pow_le_pow_left₀ hl2.le hlQ2 _
  have hPJ := Real.rpow_pos_of_pos hℓ ((J : ℝ) + 2)
  have hQJ : 0 ≤ Real.log Q ^ (J + 1) := pow_nonneg hlQ.le _
  by_cases hL1 : 1 ≤ Real.log x
  · -- the main case
    have hP2 := Real.rpow_pos_of_pos hℓ (A - 2)
    have hexp : Real.log x ^ ((J : ℝ) + 2) ≤ Real.log x ^ (A - 2) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hAdef]; linarith)
    have hi : D₁ * x / Real.log x ^ (A - 2) ≤
        D₁ / Real.log 2 ^ (J + 1) * (x * Real.log Q ^ (J + 1) / Real.log x ^ ((J : ℝ) + 2)) := by
      calc D₁ * x / Real.log x ^ (A - 2) ≤ D₁ * x / Real.log x ^ ((J : ℝ) + 2) :=
            div_le_div_of_nonneg_left (mul_nonneg hD₁0 hxr) hPJ hexp
        _ = D₁ / Real.log 2 ^ (J + 1) * (x * Real.log 2 ^ (J + 1) / Real.log x ^ ((J : ℝ) + 2)) := by
            field_simp
        _ ≤ _ := by
            gcongr
    have hii : D₂ * Real.log Q ^ A * x / Real.log x ^ (A - 2) ≤
        D₂ * (x * Real.log Q ^ (J + 1) / Real.log x ^ ((J : ℝ) + 2)) := by
      have ht := logQ_trade ε hε J Q (Real.log x) hQ hℓ hQL
      rw [← hAdef] at ht
      have e : D₂ * Real.log Q ^ A * x / Real.log x ^ (A - 2) =
          D₂ * x * (Real.log Q ^ A / Real.log x ^ (A - 2)) := by ring
      have e2 : D₂ * (x * Real.log Q ^ (J + 1) / Real.log x ^ ((J : ℝ) + 2)) =
          D₂ * x * (Real.log Q ^ (J + 1) / Real.log x ^ ((J : ℝ) + 2)) := by ring
      rw [e, e2]
      exact mul_le_mul_of_nonneg_left ht (mul_nonneg hD₂0 hxr)
    have hsplit : (D₁ + D₂ * Real.log Q ^ A) * x / Real.log x ^ (A - 2) =
        D₁ * x / Real.log x ^ (A - 2) + D₂ * Real.log Q ^ A * x / Real.log x ^ (A - 2) := by
      ring
    have hfin : ((D₁ + 1) / Real.log 2 ^ (J + 1) + D₂) * x * Real.log Q ^ (J + 1) /
        Real.log x ^ ((J : ℝ) + 2) =
        (D₁ + 1) / Real.log 2 ^ (J + 1) * (x * Real.log Q ^ (J + 1) / Real.log x ^ ((J : ℝ) + 2)) +
          D₂ * (x * Real.log Q ^ (J + 1) / Real.log x ^ ((J : ℝ) + 2)) := by ring
    have hmono : D₁ / Real.log 2 ^ (J + 1) ≤ (D₁ + 1) / Real.log 2 ^ (J + 1) :=
      div_le_div_of_nonneg_right (by linarith) hl₀.le
    have hW : 0 ≤ x * Real.log Q ^ (J + 1) / Real.log x ^ ((J : ℝ) + 2) := by positivity
    rw [hfin]
    refine hb.trans ?_
    rw [hsplit]
    have := mul_le_mul_of_nonneg_right hmono hW
    linarith
  · -- log x < 1: the trivial bound
    rw [not_le] at hL1
    have htriv : ‖∑ n ∈ Icc 1 x, f n‖ ≤ x := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ n ∈ Icc 1 x, ‖f n‖ ≤ ∑ n ∈ Icc 1 x, (1 : ℝ) := sum_le_sum fun n _ => hf1 n
        _ = x := by simp
    have hLle : Real.log x ^ ((J : ℝ) + 2) ≤ 1 :=
      Real.rpow_le_one hℓ.le hL1.le (by linarith)
    have hK : 1 / Real.log 2 ^ (J + 1) ≤ (D₁ + 1) / Real.log 2 ^ (J + 1) + D₂ := by
      have : 1 / Real.log 2 ^ (J + 1) ≤ (D₁ + 1) / Real.log 2 ^ (J + 1) :=
        div_le_div_of_nonneg_right (by linarith) hl₀.le
      linarith
    refine htriv.trans ?_
    rw [le_div_iff₀ hPJ]
    have hK0 : 0 ≤ (D₁ + 1) / Real.log 2 ^ (J + 1) + D₂ := by positivity
    calc (x : ℝ) * Real.log x ^ ((J : ℝ) + 2) ≤ x * 1 := mul_le_mul_of_nonneg_left hLle hxr
      _ = 1 / Real.log 2 ^ (J + 1) * x * Real.log 2 ^ (J + 1) := by field_simp
      _ ≤ ((D₁ + 1) / Real.log 2 ^ (J + 1) + D₂) * x * Real.log Q ^ (J + 1) := by
          gcongr

end KappaNegOne

section Endpoints

/-! ## The endpoints -/

/-- **Theorem 13.2 (the registered case) from Siegel–Walfisz**: `theorem13_2_obligation`
holds if `siegelWalfisz_obligation` does — its case `κ = 0` unconditionally (Brief 69), its
case `κ = −1` through the Prime Number Theorem with log-power error. `theorem13_2_obligation`
is reduced, not proved: Siegel–Walfisz is not proved here, and no constant downstream of it
is effective. -/
theorem theorem13_2_obligation_of_siegelWalfisz (h : siegelWalfisz_obligation) :
    MoebiusProgressions.theorem13_2_obligation :=
  theorem13_2_obligation_iff.mpr
    ⟨theorem13_2_case_zero, theorem13_2_case_neg_one_of_pnt (pntLogPowerError_of_siegelWalfisz h)⟩

/-- **Corollary 13.4 from Siegel–Walfisz**, the composition with Brief 67.
`corollary13_4_obligation` is reduced, not proved: conditional on Siegel–Walfisz. -/
theorem corollary13_4_of_siegelWalfisz (h : siegelWalfisz_obligation) :
    SmallConductor.corollary13_4_obligation :=
  MoebiusProgressions.corollary13_4_of_theorem13_2 (theorem13_2_obligation_of_siegelWalfisz h) h

open TypeI Vaughan in
/-- **The Bombieri–Vinogradov theorem for `Λ`, conditional on Siegel–Walfisz alone**: for
every `A ⩾ 1` there are `B`, `K > 0` and `x₀` with
`Σ_{q⩽Q} max_{y⩽x} max_{(a,q)=1} |Δ_Λ(y; q, a)| ⩽ K x/(log x)^A` for `x ⩾ x₀` and
`Q ⩽ √x/(log x)^B`.

The honesty frame. The result is conditional on one named input, `siegelWalfisz_obligation`
(Koukoulopoulos' Theorem 12.1, in a form his printed statement implies), which is not proved
here; its proof in the literature rests on Siegel's theorem, so no constant downstream of it
is effective. `theorem13_2_obligation`, `corollary13_4_obligation` and
`smallConductorInput_obligation` are reduced, not proved, and stay registered and frozen.
This is not the Sophie Germain conjecture and not evidence for it; it discharges none of
`wellFactorableBV_obligation`, `typeI_obligation` or the Chen-chain inputs, and the
Bombieri–Vinogradov theorem for `Λ` is not the weighted, well-factorable input a Chen-type
theorem for `2p + 1` needs. -/
theorem bombieriVinogradov_of_siegelWalfisz (h : siegelWalfisz_obligation) :
    ∀ A : ℝ, 1 ≤ A → ∃ B K : ℝ, 0 < K ∧ ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
      ∀ Q : ℕ, (Q : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B →
        ∑ q ∈ Finset.Icc 1 Q, maxDiscrepancy mangoldtSeq x q ≤
          K * x / (Real.log x) ^ A :=
  MoebiusProgressions.bombieriVinogradov_of_theorem13_2_and_siegelWalfisz
    (theorem13_2_obligation_of_siegelWalfisz h) h

end Endpoints

end MoebiusPNT

end

end PsiQ2
