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
-/

namespace PsiQ2

open Finset ArithmeticFunction

noncomputable section

namespace MoebiusPNT

open MeanValueElementary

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

end MoebiusPNT

end

end PsiQ2
