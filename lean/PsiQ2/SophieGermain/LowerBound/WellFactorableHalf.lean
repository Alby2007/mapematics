import PsiQ2.SophieGermain.LowerBound.WellFactorableHypBounded
import PsiQ2.SophieGermain.LowerBound.ChenDistribution
import PsiQ2.SophieGermain.LowerBound.ChenMainTerms
import PsiQ2.Analytic.SiegelWalfiszPi

/-!
# The corrected hypothesis `H` at level `½` (Brief 112, WS2): a non-vacuity witness

`wellFactorableLevelBounded_of_le_half` proves `wellFactorableLevelBounded_obligation θ` for
every `θ ⩽ 1/2`, with **no premise other than the side condition `θ ⩽ 1/2`**, from the library's
proved Siegel–Walfisz theorem and the Brief 71 reductions. In particular it holds at `θ = 1/2`
(`wellFactorableLevelBounded_of_le_half le_rfl`).

**Why there is no premise-free `_half` corollary.** `#obligation_audit` derives a hypothesis's
status from the head constant of a theorem's conclusion and ignores the parameter, so a
premise-free theorem concluding `wellFactorableLevelBounded_obligation (1/2)` would make the
machine status of the obligation read "proved", which is false at `29/50`. The side condition
`θ ⩽ 1/2` (an `LE.le` premise) keeps the status at "reduced", with the same meaning as for
`switchedDistributionGen_proved`: concluded only under a side condition.

**What this shows, and no more.** The corrected hypothesis is *satisfiable*: it is true at level
`½`. The level the `3/11` count needs is `29/50 > 1/2`, and **nothing here proves anything at
`29/50`**; `wellFactorableLevelBounded_obligation (29/50)` stays open. This is the level of the
Bombieri–Vinogradov theorem (`siegelWalfisz_obligation`, proved in Brief 70's
reduction; ineffective), used through `divisorWeighted_remainder_le_of_siegelWalfisz`: it bounds
`Σ_{d ⩽ 2x^{1/2−ε}} c_d·r(d)` for **every** divisor-bounded `c`, so a single-split bilinear form
at total level `θ − ε ⩽ 1/2 − ε` is a special case.

**Proof.** With `μ = (θ − ε)/2` and `M = ⌈x^μ⌉`, `N = ⌈x^{θ−ε−μ}⌉`: for `a, b` of class
`IwaniecCoeff` the bilinear remainder equals `msBilinearRemSum x a b M N`
(`bilinearRemainder_eq_msBilinearRemSum`: squarefree odd `m, n` give a squarefree odd product iff
they are coprime), which `msBilinearRemSum_regroup` writes as `Σ_{d ⩽ D} c_d·r(d)` with
`|c_d| ⩽ τ(d)` and `D = ⌊2x^{1/2−ε/2}⌋ ⩾ MN`; the divisor-weighted bound gives
`x/(log x)^{A+1}`, which is at most `2·X₁/(log x)^A` since `X₁ ⩾ x/(2 log x)`.
-/

namespace PsiQ2

open Finset Filter Real WellFactorableHyp

namespace WellFactorableHalf

/-- A nonzero coefficient of class `IwaniecCoeff` sits on a squarefree odd `m` with
`1 ⩽ m < M`. -/
theorem iw_support {z : ℝ} {M : ℕ} {a : ℕ → ℝ} (ha : IwaniecCoeff z M a) {m : ℕ}
    (h : a m ≠ 0) : Odd m ∧ Squarefree m := by
  obtain ⟨h1, h2, h4, h5⟩ := (ha m).2 h
  refine ⟨?_, h4⟩
  by_contra hodd
  have heven : Even m := Nat.not_odd_iff_even.mp hodd
  have h2m : 2 ∣ m := even_iff_two_dvd.mp heven
  exact (h5 2 Nat.prime_two h2m).1 rfl

/-- For coefficients of class `IwaniecCoeff`, the bilinear remainder of `WellFactorableHyp` is
`msBilinearRemSum`. -/
theorem bilinearRemainder_eq_msBilinearRemSum {z : ℝ} {M N : ℕ} {a b : ℕ → ℝ} (x : ℕ)
    (ha : IwaniecCoeff z M a) (hb : IwaniecCoeff z N b) :
    bilinearRemainder x M N a b = msBilinearRemSum x a b M N := by
  have haM : a M = 0 := by
    by_contra h
    exact lt_irrefl _ ((ha M).2 h).2.1
  have hbN : b N = 0 := by
    by_contra h
    exact lt_irrefl _ ((hb N).2 h).2.1
  unfold bilinearRemainder msBilinearRemSum
  rw [Finset.sum_range_succ]
  simp only [Finset.sum_range_succ (n := N), haM, hbN, zero_mul, mul_zero, ite_self,
    Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hab : a m * b n = 0
  · simp [hab]
  · have hm : a m ≠ 0 := fun h => hab (by simp [h])
    have hn : b n ≠ 0 := fun h => hab (by simp [h])
    obtain ⟨hmo, hms⟩ := iw_support ha hm
    obtain ⟨hno, hns⟩ := iw_support hb hn
    have hiff : (Odd (m * n) ∧ Squarefree (m * n)) ↔ Nat.Coprime m n := by
      rw [Nat.squarefree_mul_iff]
      exact ⟨fun h => h.2.1, fun h => ⟨hmo.mul hno, h, hms, hns⟩⟩
    by_cases hc : Nat.Coprime m n
    · simp [hc, hiff.mpr hc]
    · have : ¬ (Odd (m * n) ∧ Squarefree (m * n)) := fun h => hc (hiff.mp h)
      simp [hc, this]

/-- `⌈x^t⌉ ⩽ 2·x^t` for `x ⩾ 1`. -/
theorem ceil_rpow_le {x : ℕ} (hx : 1 ≤ x) (t : ℝ) (ht : 0 ≤ t) :
    (⌈(x : ℝ) ^ t⌉₊ : ℝ) ≤ 2 * (x : ℝ) ^ t := by
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have h1 : (1 : ℝ) ≤ (x : ℝ) ^ t := Real.one_le_rpow hx1 ht
  have := Nat.ceil_lt_add_one (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ x) t)
  linarith

/-- The product of the two lengths is at most `4·x^{θ−ε}`. -/
theorem lengths_mul_le {x : ℕ} (hx : 1 ≤ x) {θ ε μ : ℝ} (hθε : 0 < θ - ε) (hμ : 0 ≤ μ)
    (hν : 0 ≤ θ - ε - μ) :
    ((splitM x μ * splitN x θ ε μ : ℕ) : ℝ) ≤ 4 * (x : ℝ) ^ (θ - ε) := by
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have h1 := ceil_rpow_le hx μ hμ
  have h2 := ceil_rpow_le hx (θ - ε - μ) hν
  have hpow : (x : ℝ) ^ μ * (x : ℝ) ^ (θ - ε - μ) = (x : ℝ) ^ (θ - ε) := by
    rw [← Real.rpow_add' hx0 (by linarith : μ + (θ - ε - μ) ≠ 0)]
    congr 1; ring
  unfold splitM splitN
  push_cast
  calc (⌈(x : ℝ) ^ μ⌉₊ : ℝ) * ⌈(x : ℝ) ^ (θ - ε - μ)⌉₊
      ≤ (2 * (x : ℝ) ^ μ) * (2 * (x : ℝ) ^ (θ - ε - μ)) :=
        mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
    _ = 4 * ((x : ℝ) ^ μ * (x : ℝ) ^ (θ - ε - μ)) := by ring
    _ = 4 * (x : ℝ) ^ (θ - ε) := by rw [hpow]

end WellFactorableHalf

open WellFactorableHalf

/-- **The corrected hypothesis holds at every level `θ ⩽ 1/2`, with no premise** (Brief 112,
WS2). From the proved Siegel–Walfisz theorem and the Brief 71 reductions; ineffective
(`siegelWalfisz_obligation` rests on Siegel's theorem). **It says nothing at `29/50`**:
`wellFactorableLevelBounded_obligation (29/50)` stays open. A non-vacuity witness for the
corrected statement, not evidence toward the Sophie Germain conjecture. -/
theorem wellFactorableLevelBounded_of_le_half {θ : ℝ} (hθ : θ ≤ 1 / 2) :
    wellFactorableLevelBounded_obligation θ := by
  intro ε hε hεθ
  have hθε : 0 < θ - ε := by linarith
  refine ⟨(θ - ε) / 2, by linarith, by linarith, ?_⟩
  intro A hA
  obtain ⟨x₁, hx₁⟩ := ChenDistribution.divisorWeighted_remainder_le_of_siegelWalfisz
    siegelWalfisz_proved (A + 1) (ε / 2) (by linarith) (by linarith)
  have hev : ∀ᶠ x : ℕ in atTop, (2 : ℝ) ≤ (x : ℝ) ^ (ε / 2) := by
    exact ((tendsto_rpow_atTop (by linarith : 0 < ε / 2)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  obtain ⟨x₂, hx₂⟩ := Filter.eventually_atTop.mp hev
  refine ⟨2, by norm_num, max (max x₁ x₂) 2, fun x hx z _ a b ha hb => ?_⟩
  have hx1 : x₁ ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hx2 : x₂ ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hx3 : 2 ≤ x := (le_max_right _ _).trans hx
  have hxr : (2 : ℝ) ≤ x := by exact_mod_cast hx3
  have hxpos : (0 : ℝ) < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  -- the lengths fit under the level of Siegel–Walfisz
  have hMN := lengths_mul_le (by omega : 1 ≤ x) (θ := θ) (ε := ε) (μ := (θ - ε) / 2)
    hθε (by linarith) (by linarith)
  have hpow : 4 * (x : ℝ) ^ (θ - ε) ≤ 2 * (x : ℝ) ^ (1 / 2 - ε / 2) := by
    have h2 := hx₂ x hx2
    have hle : (x : ℝ) ^ (θ - ε) ≤ (x : ℝ) ^ (1 / 2 - ε) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hsplit : (x : ℝ) ^ (1 / 2 - ε / 2) = (x : ℝ) ^ (1 / 2 - ε) * (x : ℝ) ^ (ε / 2) := by
      rw [← Real.rpow_add hxpos]; congr 1; ring
    have hnn : 0 ≤ (x : ℝ) ^ (1 / 2 - ε) := Real.rpow_nonneg hxpos.le _
    rw [hsplit]
    nlinarith
  set D : ℕ := ⌊2 * (x : ℝ) ^ (1 / 2 - ε / 2)⌋₊ with hD
  have hMND : splitM x ((θ - ε) / 2) * splitN x θ ε ((θ - ε) / 2) ≤ D :=
    Nat.le_floor (by exact_mod_cast hMN.trans hpow)
  obtain ⟨c, hc, heq⟩ := ChenDistribution.msBilinearRemSum_regroup x a b (splitM x ((θ - ε) / 2))
    (splitN x θ ε ((θ - ε) / 2)) D (fun m => (ha m).1) (fun n => (hb n).1) hMND
  rw [bilinearRemainder_eq_msBilinearRemSum x ha hb, heq]
  have key := hx₁ x hx1 ((Icc 1 D).filter (fun r => Odd r)) c subset_rfl (fun r _ => hc r)
  have hX := ChenMainTerms.msLogWeightSum_ge_half x hx3
  have hLp : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hL A
  have hLA : Real.log x ^ (A + 1) = Real.log x ^ A * Real.log x := Real.rpow_add_one hL.ne' A
  refine key.trans ?_
  rw [hLA, div_le_div_iff₀ (by positivity) hLp]
  have : (x : ℝ) ≤ 2 * msLogWeightSum x * Real.log x := by
    have := (div_le_iff₀ hL).mp (by linarith : 1 / 2 * (x : ℝ) / Real.log x ≤ msLogWeightSum x)
    linarith
  nlinarith [mul_pos hLp hL, hLp.le]

end PsiQ2
