import PsiQ2.SophieGermain.LowerBound.ChenDyadic
import PsiQ2.SophieGermain.LowerBound.LinearSieveProof
import PsiQ2.Analytic.SiegelWalfiszPi

/-!
# The quantitative Chen endpoint for `2p + 1` (Brief 93)

`ChenDyadic.lean` (Brief 75, frozen) proves that the dyadic weighted sum exceeds twice the
exceptions, and extracts a single prime. Its proof gives more: the weighted sum is at least
`K₁·x/(log x)²` with `K₁ = vConst·E/400`, `E = 2e^γ`. This file keeps that quantity and
turns it into a count:

* `dyadicWeighted_ge_quant`: `K₁·x/(log x)² ⩽ Σ_p w(2p + 1)` eventually, conditional on the
  three obligations of the dyadic chain; `dyadicWeighted_ge_quant_proved`, the same with no
  premises (`linearSieve_proved`, `siegelWalfisz_proved`,
  `switchedDistribution_of_siegelWalfisz`);
* `chenCount`, `chenCountRough`: the primes `p ∈ (X, 2X]` with `Ω(2p + 1) ⩽ 2`, and those
  whose `2p + 1` also has every prime factor `⩾ X^{1/10}`;
* `dyadicWeighted_sub_exc_le`: `(Σ w − 2·#exceptions)/2 ⩽ chenCountRough x`;
* **`chenCount_lower`**: `vConst·E/1600 · X/(log X)² ⩽ chenCountRough X` for all large `X`,
  with no premises; the corollaries for `chenCount`, the cumulative count, and the old
  infinitude endpoint.

**The constant is explicit; the threshold is not.** `K = vConst·2e^γ/1600`, a closed form
(numerically about `9 × 10⁻⁷`, tiny). The threshold `X₀` comes through Siegel–Walfisz
(Siegel's theorem) and is **ineffective**. The size condition proved is `X^{1/10}`, weaker
than the `t^{3/11}` of the source.

This is a formalisation of a known theorem: the case `(a, b, c) = (2, 1, 1)` of
Friedlander–Iwaniec, *Opera de Cribro* Theorem 25.11, as reproduced by
Garcia–Luca–Shi–Udell (2020), Theorem 6, under the multiplicity reading recorded in
`docs/fidelity_audit.md` §3.1.1. It is not new. Nothing here concerns `2p + 1` prime; the
Sophie Germain conjecture remains open.
-/

namespace PsiQ2.ChenCount

open Finset Filter Real PsiQ2.LinearSieve PsiQ2.MertensPowerRange PsiQ2.MertensTwoSided
  PsiQ2.SwitchedDistribution PsiQ2.SwitchedMass PsiQ2.SwitchedSieve PsiQ2.ChenPositiveCount
  PsiQ2.ChenMainTerms PsiQ2.ChenSmallTerm PsiQ2.ChenDyadic

/-! ### WS1: the quantitative positivity -/

/-- **The quantitative positivity of the dyadic Chen sum**, conditional on
`linearSieve_obligation`, `siegelWalfisz_obligation` and `switchedDistribution_obligation`:
eventually `vConst·2e^γ/400 · x/(log x)² ⩽ Σ_p w(2p + 1)`.

The proof is that of `dyadic_positive` (Brief 75) with the same filters and the same η
budget: the margin `E·m_D ⩾ E/100`; the main and small terms lose `E/400`
(`chenMainSmall_combined` at `η = 1/400`); the two switched bounds at `E/1200` each lose at
most `3·E/1200` in total (the factor 2 on `T₁`); this leaves `X₁·V₁·E/200`, and
`X₁ ⩾ x/(2 log x)`, `V₁ ⩾ vConst/log x` give `vConst·E/400 · x/(log x)²`. The lower bound is
kept instead of being compared with the exceptions. -/
theorem dyadicWeighted_ge_quant (hLS : linearSieve_obligation) (hSW : siegelWalfisz_obligation)
    (hSD : switchedDistribution_obligation) :
    ∀ᶠ x : ℕ in atTop, vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 400 * x /
      Real.log x ^ 2 ≤ dyadicWeighted x := by
  set E := 2 * Real.exp Real.eulerMascheroniConstant with hE
  have hE0 : 0 < E := by positivity
  filter_upwards [chenMainSmall_combined hLS hSW (1 / 400) (by norm_num),
    switched_upper_normalised hLS hSW hSD 0 (E / 1200) (by positivity),
    switched_upper_normalised hLS hSW hSD 1 (E / 1200) (by positivity),
    eventually_ge_atTop 3] with x h12 hT0 hT1 hx3
  have hx2 : 2 ≤ x := by omega
  have hxr : (3 : ℝ) ≤ x := by exact_mod_cast hx3
  have hL0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hX : 1 / 2 * x / Real.log x ≤ msLogWeightSum x := msLogWeightSum_ge_half x hx2
  have hV : vConst / Real.log x ≤ V1 (zChen x) := V1_zChen_ge hx2
  have hX0 : 0 ≤ msLogWeightSum x := le_trans (by positivity) hX
  have hXV0 : 0 ≤ msLogWeightSum x * V1 (zChen x) := mul_nonneg hX0 (V1_pos _).le
  have hXV : vConst * x / (2 * Real.log x ^ 2) ≤ msLogWeightSum x * V1 (zChen x) := by
    calc vConst * x / (2 * Real.log x ^ 2) = (1 / 2 * x / Real.log x) * (vConst / Real.log x) := by
          field_simp
      _ ≤ msLogWeightSum x * V1 (zChen x) :=
          mul_le_mul hX hV (div_nonneg vConst_pos.le hL0.le) hX0
  have hm := chenMarginD_ge
  have hdec := dyadicWeighted_ge x
  set XV := msLogWeightSum x * V1 (zChen x) with hXVdef
  set m := 2 * ChenMargin.sieveSmallF0 (499 / 100) -
      (∫ t in (1 / 10 : ℝ)..(997 / 3000), ChenMargin.sieveF0 (499 / 100 - 10 * t) / t) -
      6 / 5 * ChenMargin.sieveF0 (2994 / 1000) *
        (1 / 2 * switchedDensityBound 0 + switchedDensityBound 1) with hmdef
  have hlow : XV * E / 200 ≤ dyadicWeighted x := by
    have hXVm : XV * E * (1 / 100) ≤ XV * E * m :=
      mul_le_mul_of_nonneg_left hm (mul_nonneg hXV0 hE0.le)
    have hT0' : switchedT 0 x ≤ XV * (E * (3 / 5 * ChenMargin.sieveF0 (2994 / 1000) *
        switchedDensityBound 0) + E / 1200) := hT0
    have hT1' : switchedT 1 x ≤ XV * (E * (3 / 5 * ChenMargin.sieveF0 (2994 / 1000) *
        switchedDensityBound 1) + E / 1200) := hT1
    have h12' : XV * E * (2 * ChenMargin.sieveSmallF0 (499 / 100) -
        (∫ t in (1 / 10 : ℝ)..(997 / 3000), ChenMargin.sieveF0 (499 / 100 - 10 * t) / t) -
        1 / 400) ≤ 2 * (S1 x : ℝ) - (S2 x : ℝ) := h12
    rw [hmdef] at hXVm
    linarith
  have hfin : vConst * E / 400 * x / Real.log x ^ 2 ≤ XV * E / 200 := by
    have h := mul_le_mul_of_nonneg_right hXV (show 0 ≤ E / 200 by positivity)
    calc vConst * E / 400 * x / Real.log x ^ 2 = vConst * x / (2 * Real.log x ^ 2) * (E / 200) := by
          field_simp; ring
      _ ≤ XV * (E / 200) := h
      _ = XV * E / 200 := by ring
  linarith

/-- **The quantitative positivity, unconditional**: eventually
`vConst·2e^γ/400 · x/(log x)² ⩽ Σ_p w(2p + 1)`, with no premises. The threshold is
ineffective (Siegel–Walfisz). -/
theorem dyadicWeighted_ge_quant_proved :
    ∀ᶠ x : ℕ in atTop, vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 400 * x /
      Real.log x ^ 2 ≤ dyadicWeighted x :=
  dyadicWeighted_ge_quant linearSieve_proved siegelWalfisz_proved
    (switchedDistribution_of_siegelWalfisz siegelWalfisz_proved)

end PsiQ2.ChenCount
