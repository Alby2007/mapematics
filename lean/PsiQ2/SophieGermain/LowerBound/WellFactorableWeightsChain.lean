import PsiQ2.SophieGermain.LowerBound.WellFactorableWeights
import PsiQ2.SophieGermain.LowerBound.ChenMainTermsWF
import PsiQ2.SophieGermain.LowerBound.ChenMainTermsGen

/-!
# The sieve's pieces are well factorable (Brief 113, WS3)

Brief 108's presifted lower remainder is a sum, over the signatures `σ` and the subsets
`T ⊆ Q₀` of the small primes, of bilinear forms `bilinearRemainder x _ _ (shiftCoef … a_σ) b_σ`
(`IwaniecInstance.presift_remainder_eq`). The bilinear form is a sum `Σ_d λ(d) r(𝒜_x, d)` of a
**weight** that does not depend on the split `(M, N)`: `bilinear_sigma_eq` with `R` the indicator
of `d` gives `λ(d)` as a sum over the sets of primes in the box, with no `M`, `N` in it. This file
defines that weight (`pieceWeight`), shows it factors at every split whose lengths fit
(`piece_factor`), and so is well factorable in the sense of `WellFactorableAt`. No new
combinatorics: the per-signature split of Brief 105 is re-read as a statement about weights.

Everything here is unconditional. The hypothesis `H₂` (`wellFactorableWeights_obligation`, open)
enters only in the later declarations of this file that name it as a premise.
-/

namespace PsiQ2

namespace WellFactorableWeightsChain

open Finset WellFactorableHyp WellFactorableWeights IwaniecWeights IwaniecSplit IwaniecMain
  ChenMainTerms ChenPositiveCount MertensPowerRange ChenParamsGen IwaniecInstance Filter Real
  LinearSieve ChenMainTermsGen ChenMainTermsWF
open LinearSieveMain (Vb)

/-- The signature-`σ` form of Brief 105 against a test function `R`: the sum over the sets of
primes in the box with large-part signature `σ`, of the lower weight times `R` of the product. It
does not depend on any split `(M, N)`. -/
noncomputable def sigForm (D ε : ℝ) (PL : Finset ℕ) (σ : Multiset ℕ) (R : ℕ → ℝ) : ℝ :=
  ∑ T ∈ (largePart D ε PL).powerset, ∑ d ∈ (smallPart D ε PL).powerset,
    if sig (bI D ε) T = σ then lamLow D ε σ d * R (∏ p ∈ T ∪ d, p) else 0

/-- **The piece weight** of the signature `σ` and the small-prime subset `T`:
`λ_{σ,T}(d) = (−1)^{|T|}·Σ_{boxes} (lower weight)·[∏T·∏box = d]`. -/
noncomputable def pieceWeight (D ε : ℝ) (PL : Finset ℕ) (σ : Multiset ℕ) (T : Finset ℕ) (d : ℕ) :
    ℝ :=
  (-1 : ℝ) ^ T.card *
    sigForm D ε PL σ (fun e => if (∏ p ∈ T, p) * e = d then 1 else 0)

/-- **A piece factors at every split whose lengths fit**: the weight `pieceWeight σ T` equals the
factored weight of the coefficients `shiftCoef (∏T) (−1)^{|T|} a_σ`, `b_σ` at any lengths
`M' ⩾ (∏Q₀)·lenM`, `N' ⩾ lenN`. Unconditional. -/
theorem piece_factor {z w M N D ε : ℝ} (hD : 1 < D) (hε : 0 < ε) (hε1 : ε ≤ 1)
    {PL Q₀ : Finset ℕ} (hPL : ∀ p ∈ PL, p.Prime ∧ p ≠ 2 ∧ (p : ℝ) < z ∧ w ≤ (p : ℝ))
    (hQ : ∀ p ∈ Q₀, p.Prime ∧ p ≠ 2 ∧ (p : ℝ) < w) (hwz : w ≤ z) (hzD : z ^ 2 ≤ D)
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hMN : D ≤ M * N)
    {σ : Multiset ℕ} (hσ : σ ∈ sigSet D ε PL) {T : Finset ℕ} (hT : T ⊆ Q₀) {M' N' : ℕ}
    (hM' : (∏ p ∈ Q₀, p) * lenM D ε M ≤ M') (hN' : lenN ε N ≤ N') (d : ℕ) :
    factoredWeight M' N'
        (shiftCoef (∏ p ∈ T, p) ((-1 : ℝ) ^ T.card) (coefA D ε M N PL (lamLow D ε) σ))
        (coefB D ε M N PL σ) d = pieceWeight D ε PL σ T d := by
  have hPLz : ∀ p ∈ PL, p.Prime ∧ p ≠ 2 ∧ (p : ℝ) < z := fun p hp =>
    ⟨(hPL p hp).1, (hPL p hp).2.1, (hPL p hp).2.2.1⟩
  have hPLw : ∀ p ∈ PL, p.Prime ∧ w ≤ (p : ℝ) := fun p hp =>
    ⟨(hPL p hp).1, (hPL p hp).2.2.2⟩
  have hPr : ∀ p ∈ PL, p.Prime := fun p hp => (hPL p hp).1
  have hQr : ∀ p ∈ Q₀, p.Prime := fun p hp => (hQ p hp).1
  obtain ⟨hc, hd⟩ := lamLow_props hD hε hε1 (sq_le_of_lt hPLz hzD)
  have hQz : ∀ p ∈ Q₀, p.Prime ∧ p ≠ 2 ∧ (p : ℝ) < z := fun p hp =>
    ⟨(hQ p hp).1, (hQ p hp).2.1, lt_of_lt_of_le (hQ p hp).2.2 hwz⟩
  have hA : IwaniecCoeff z (lenM D ε M) (coefA D ε M N PL (lamLow D ε) σ) :=
    coefA_iwaniecCoeff hD hε hPLz hM hN hMN _ (abs_lamLow_le D ε) hd (sigC2_of_mem_sigSet hσ)
  have hB : IwaniecCoeff z (lenN ε N) (coefB D ε M N PL σ) :=
    coefB_iwaniecCoeff hD hε hPLz hM hN hMN (sigC2_of_mem_sigSet hσ)
  have hcopB : ∀ n, coefB D ε M N PL σ n ≠ 0 → Nat.Coprime (∏ p ∈ T, p) n := by
    intro n hn
    obtain ⟨B, hB', rfl⟩ := coefB_support hn
    have hBP : B ⊆ PL := fun p hp => (mem_filter.mp ((mem_powerset.mp hB') hp)).1
    exact coprime_of_lt_ge
      (fun q hq hqd => primeFactor_lt (fun p hp => ⟨hQr p (hT hp), (hQ p (hT hp)).2.2⟩) hq hqd)
      (fun q hq hqd => primeFactor_ge hPLw hBP hq hqd)
  have hTle : ∏ p ∈ T, p ≤ ∏ p ∈ Q₀, p :=
    Nat.le_of_dvd (prod_pos fun p hp => (hQr p hp).pos) (prod_dvd_prod_of_subset _ _ _ hT)
  obtain ⟨h1, -, -⟩ := IwaniecSplit.prod_primes_props (fun p hp => hQz p (hT hp))
  have hbs := bilinear_shift (fun e => if e = d then (1 : ℝ) else 0)
    (Lm := lenM D ε M) (Ln := lenN ε N) (M' := M') (N' := N') ((-1 : ℝ) ^ T.card)
    (coefA D ε M N PL (lamLow D ε) σ) (coefB D ε M N PL σ) h1
    (fun m hm => ((hA m).2 hm).2.1) (fun n hn => ((hB n).2 hn).2.1) hcopB
    ((Nat.mul_le_mul_right _ hTle).trans hM') hN'
  have hsig := bilinear_sigma_eq hD hε hPr hM hN hMN (lamLow D ε) hd
    (fun e => if (∏ p ∈ T, p) * e = d then (1 : ℝ) else 0) (sigC2_of_mem_sigSet hσ)
  have e1 : factoredWeight M' N'
        (shiftCoef (∏ p ∈ T, p) ((-1 : ℝ) ^ T.card) (coefA D ε M N PL (lamLow D ε) σ))
        (coefB D ε M N PL σ) d =
      ∑ k ∈ range M', ∑ n ∈ (range N').filter (fun n => Nat.Coprime k n),
        shiftCoef (∏ p ∈ T, p) ((-1 : ℝ) ^ T.card) (coefA D ε M N PL (lamLow D ε) σ) k *
          coefB D ε M N PL σ n * (if k * n = d then (1 : ℝ) else 0) := by
    unfold factoredWeight
    refine sum_congr rfl fun k _ => sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  rw [e1, hbs]
  unfold pieceWeight sigForm
  rw [← hsig]
  refine congrArg _ (sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_)
  rw [mul_assoc (∏ p ∈ T, p) m n]


/-- **Each piece is well factorable** at level exponent `t`, margin `τ`: for every split exponent
`μ ∈ [τ, t − τ]` for which the lengths fit at some `M`, `N` (hypothesis `hlenU`), the weight
`pieceWeight σ T` is the factored weight of coefficients with `IwaniecCoeff` at the lengths
`⌈x^μ⌉`, `⌈x^{t−μ}⌉`. Unconditional. -/
theorem piece_wf (x : ℕ) {z w D ε t τ : ℝ} (hD : 1 < D) (hε : 0 < ε) (hε1 : ε ≤ 1)
    {PL Q₀ : Finset ℕ} (hPL : ∀ p ∈ PL, p.Prime ∧ p ≠ 2 ∧ (p : ℝ) < z ∧ w ≤ (p : ℝ))
    (hQ : ∀ p ∈ Q₀, p.Prime ∧ p ≠ 2 ∧ (p : ℝ) < w) (hwz : w ≤ z) (hzD : z ^ 2 ≤ D)
    {σ : Multiset ℕ} (hσ : σ ∈ sigSet D ε PL) {T : Finset ℕ} (hT : T ⊆ Q₀)
    (hlenU : ∀ μ : ℝ, τ ≤ μ → μ ≤ t - τ → ∃ M N : ℝ, 1 ≤ M ∧ 1 ≤ N ∧ D ≤ M * N ∧
      (∏ p ∈ Q₀, p) * lenM D ε M ≤ ⌈(x : ℝ) ^ μ⌉₊ ∧ lenN ε N ≤ ⌈(x : ℝ) ^ (t - μ)⌉₊) :
    WellFactorableAt x t τ z (pieceWeight D ε PL σ T) := by
  intro μ h1 h2
  obtain ⟨M, N, hM, hN, hMN, hlm, hln⟩ := hlenU μ h1 h2
  obtain ⟨-, hcoef, -⟩ := presift_remainder_eq x hD hε hε1 hPL hQ hwz hzD hM hN hMN
  obtain ⟨ha, hb⟩ := hcoef σ hσ T (mem_powerset.mpr hT)
  exact ⟨_, _, iwaniecCoeff_mono ha hlm, iwaniecCoeff_mono hb hln,
    fun d => (piece_factor hD hε hε1 hPL hQ hwz hzD hM hN hMN hσ hT hlm hln d).symm⟩

open Filter in
/-- `eventually_len_le`, uniformly in the exponents: eventually in `x`, for **all** `a`, `μ` with
`κ ⩽ μ` and `a ⩽ μ − κ`, `c·(x^a + 1) ⩽ x^μ`. -/
theorem eventually_len_le_uniform {c κ : ℝ} (hc : 1 ≤ c) (hκ : 0 < κ) :
    ∀ᶠ x : ℕ in atTop, ∀ a μ : ℝ, κ ≤ μ → a ≤ μ - κ → c * ((x : ℝ) ^ a + 1) ≤ (x : ℝ) ^ μ := by
  have hlim : Tendsto (fun x : ℕ => (x : ℝ) ^ κ) atTop atTop :=
    (tendsto_rpow_atTop hκ).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually_ge_atTop (2 * c), eventually_ge_atTop 1] with x hx hx1 a μ hκμ ha
  have hx1r : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  have hxp : (0 : ℝ) < x := by linarith
  have hy1 : (1 : ℝ) ≤ (x : ℝ) ^ (μ - κ) := Real.one_le_rpow hx1r (by linarith)
  have hay : (x : ℝ) ^ a ≤ (x : ℝ) ^ (μ - κ) := Real.rpow_le_rpow_of_exponent_le hx1r ha
  have hxm : (x : ℝ) ^ μ = (x : ℝ) ^ κ * (x : ℝ) ^ (μ - κ) := by
    rw [← Real.rpow_add hxp]; congr 1; ring
  rw [hxm]
  nlinarith [mul_le_mul_of_nonneg_right hx (by linarith : (0 : ℝ) ≤ (x : ℝ) ^ (μ - κ))]

open Filter in
/-- **The lengths fit at every split of the window** (uniform in `μ`): with the exponent
inequalities of `exists_split_exponents` at the margin `τ`, eventually in `x`, for every
`μ ∈ [τ, t − τ]` there are exponents `m₁, n₁ ⩾ 0` with `m₁ + n₁ = θ'` whose lengths fit
`⌈x^μ⌉`, `⌈x^{t−μ}⌉`. -/
theorem eventually_lengths_window (cw : ℕ) (hcw : 1 ≤ cw) {t τ θ' ε κ κ' : ℝ}
    (hκ : 0 < κ) (hκ' : 0 < κ') (hκτ : κ ≤ τ) (hκ'τ : κ' ≤ τ) (hθ'0 : 0 < θ') (hε0 : 0 ≤ ε)
    (hμ : κ + θ' * ε ≤ τ) (hsum : κ + κ' + θ' * (ε + eta ε) ≤ t - θ') :
    ∀ᶠ x : ℕ in atTop, ∀ μ : ℝ, τ ≤ μ → μ ≤ t - τ → ∃ m₁ n₁ : ℝ, 0 ≤ m₁ ∧ 0 ≤ n₁ ∧
      m₁ + n₁ = θ' ∧ cw * lenM ((x : ℝ) ^ θ') ε ((x : ℝ) ^ m₁) ≤ ⌈(x : ℝ) ^ μ⌉₊ ∧
        lenN ε ((x : ℝ) ^ n₁) ≤ ⌈(x : ℝ) ^ (t - μ)⌉₊ := by
  have hcw' : (1 : ℝ) ≤ cw := by exact_mod_cast hcw
  have hη : 0 ≤ eta ε := by unfold eta; positivity
  filter_upwards [eventually_len_le_uniform hcw' hκ, eventually_len_le_uniform (le_refl (1 : ℝ)) hκ',
    eventually_ge_atTop 1] with x h1 h2 hx μ hμ1 hμ2
  obtain ⟨m₁, n₁, hm₁, hn₁, hsplit, ha, hb⟩ := exists_split_exponents (θ' := θ') (ε := ε)
    (η := eta ε) (μ := μ) (ν := t - μ) (κ := κ) (κ' := κ') hθ'0 hε0 hη hκ.le hκ'.le
    (by linarith) (by linarith) (by linarith)
  refine ⟨m₁, n₁, hm₁, hn₁, hsplit, ?_, ?_⟩
  · have hle := lenM_pow_le x hx θ' m₁ ε
    have hc : ((cw * lenM ((x : ℝ) ^ θ') ε ((x : ℝ) ^ m₁) : ℕ) : ℝ) ≤ (x : ℝ) ^ μ := by
      push_cast
      calc (cw : ℝ) * (lenM ((x : ℝ) ^ θ') ε ((x : ℝ) ^ m₁) : ℝ)
          ≤ cw * ((x : ℝ) ^ (θ' * ε + m₁ * (1 + eta ε)) + 1) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ ≤ (x : ℝ) ^ μ := h1 _ μ (by linarith) ha
    exact_mod_cast hc.trans (Nat.le_ceil _)
  · have hle := lenN_pow_le x hx n₁ ε
    have hc : (lenN ε ((x : ℝ) ^ n₁) : ℝ) ≤ (x : ℝ) ^ (t - μ) := by
      calc (lenN ε ((x : ℝ) ^ n₁) : ℝ) ≤ (x : ℝ) ^ (n₁ * (1 + eta ε)) + 1 := hle
        _ = 1 * ((x : ℝ) ^ (n₁ * (1 + eta ε)) + 1) := (one_mul _).symm
        _ ≤ _ := h2 _ (t - μ) (by linarith) hb
    exact_mod_cast hc.trans (Nat.le_ceil _)

/-- **The presifted lower remainder, bounded through `H₂`'s hypothesis.** If every well-factorable
weight (margin `τ`) has `|Σ_{d < ⌈x^t⌉} λ(d) r(d)| ⩽ B` (`hHx`, the instance of `H₂` at this `x`;
`H₂` is **not** assumed in this lemma), and the lengths fit at every split of the window, then
the sum of the bilinear forms is at most `(⌊ε⁻¹¹⌋ + 2)^{⌊ε⁻²⌋}·2^{|Q₀|}·B`. -/
theorem presift_remainder_le_wf (x : ℕ) {z w M N D ε t τ B μ₀ : ℝ} {PL Q₀ : Finset ℕ}
    (hx : 1 ≤ x) (hD : 1 < D) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hPL : ∀ p ∈ PL, p.Prime ∧ p ≠ 2 ∧ (p : ℝ) < z ∧ w ≤ (p : ℝ))
    (hQ : ∀ p ∈ Q₀, p.Prime ∧ p ≠ 2 ∧ (p : ℝ) < w) (hwz : w ≤ z) (hzD : z ^ 2 ≤ D)
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hMN : D ≤ M * N) (hμ₀1 : τ ≤ μ₀) (hμ₀2 : μ₀ ≤ t - τ)
    (hlenU : ∀ μ : ℝ, τ ≤ μ → μ ≤ t - τ → ∃ M N : ℝ, 1 ≤ M ∧ 1 ≤ N ∧ D ≤ M * N ∧
      (∏ p ∈ Q₀, p) * lenM D ε M ≤ ⌈(x : ℝ) ^ μ⌉₊ ∧ lenN ε N ≤ ⌈(x : ℝ) ^ (t - μ)⌉₊)
    (hlm0 : (∏ p ∈ Q₀, p) * lenM D ε M ≤ ⌈(x : ℝ) ^ μ₀⌉₊)
    (hln0 : lenN ε N ≤ ⌈(x : ℝ) ^ (t - μ₀)⌉₊) (hB : 0 ≤ B)
    (hHx : ∀ lam : ℕ → ℝ, WellFactorableAt x t τ z lam →
      |∑ d ∈ range ⌈(x : ℝ) ^ t⌉₊, lam d * msRemainder x d| ≤ B) :
    |∑ σ ∈ sigSet D ε PL, ∑ T ∈ Q₀.powerset,
        bilinearRemainder x ((∏ p ∈ Q₀, p) * lenM D ε M) (lenN ε N)
          (shiftCoef (∏ p ∈ T, p) ((-1 : ℝ) ^ T.card) (coefA D ε M N PL (lamLow D ε) σ))
          (coefB D ε M N PL σ)| ≤
      ((⌊1 / ε ^ 11⌋₊ + 2) ^ ⌊1 / ε ^ 2⌋₊ : ℕ) * (2 ^ Q₀.card : ℕ) * B := by
  obtain ⟨-, hcoef, hcard⟩ := presift_remainder_eq x hD hε hε1 hPL hQ hwz hzD hM hN hMN
  have hterm : ∀ σ ∈ sigSet D ε PL, ∀ T ∈ Q₀.powerset,
      |bilinearRemainder x ((∏ p ∈ Q₀, p) * lenM D ε M) (lenN ε N)
          (shiftCoef (∏ p ∈ T, p) ((-1 : ℝ) ^ T.card) (coefA D ε M N PL (lamLow D ε) σ))
          (coefB D ε M N PL σ)| ≤ B := by
    intro σ hσ T hT
    obtain ⟨ha, hb⟩ := hcoef σ hσ T hT
    have hT' := mem_powerset.mp hT
    rw [bilinearRemainder_extend x (M := (∏ p ∈ Q₀, p) * lenM D ε M) (N := lenN ε N)
      (M' := ⌈(x : ℝ) ^ μ₀⌉₊) (N' := ⌈(x : ℝ) ^ (t - μ₀)⌉₊) (fun m hm => ((ha m).2 hm).2.1)
      (fun n hn => ((hb n).2 hn).2.1) hlm0 hln0 |>.symm, ← sum_factored_eq_bilinear hx t μ₀]
    have hpf : ∀ d, factoredWeight ⌈(x : ℝ) ^ μ₀⌉₊ ⌈(x : ℝ) ^ (t - μ₀)⌉₊
        (shiftCoef (∏ p ∈ T, p) ((-1 : ℝ) ^ T.card) (coefA D ε M N PL (lamLow D ε) σ))
        (coefB D ε M N PL σ) d = pieceWeight D ε PL σ T d := fun d =>
      piece_factor hD hε hε1 hPL hQ hwz hzD hM hN hMN hσ hT' hlm0 hln0 d
    simp_rw [hpf]
    exact hHx _ (piece_wf x hD hε hε1 hPL hQ hwz hzD hσ hT' hlenU)
  calc _ ≤ ∑ σ ∈ sigSet D ε PL, |∑ T ∈ Q₀.powerset, _| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ σ ∈ sigSet D ε PL, ∑ T ∈ Q₀.powerset, B := by
        refine sum_le_sum fun σ hσ => (abs_sum_le_sum_abs _ _).trans ?_
        exact sum_le_sum fun T hT => hterm σ hσ T hT
    _ = ((sigSet D ε PL).card : ℝ) * ((2 ^ Q₀.card : ℕ) : ℝ) * B := by
        simp only [sum_const, card_powerset, nsmul_eq_mul]
        push_cast; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hB
        exact_mod_cast hcard


/-- **The pointwise inequality, through `H₂`'s hypothesis** (the analogue of
`ChenMainTermsWF.wf_pointwise`): for one `x`, with every condition of the sieve, the lengths
fitting at every split of the window `[τ, θ − εH − τ]` (`hlenU`) and the instance of `H₂` at this
`x` (`hHx`) as hypotheses, `X₁·V₁(x^α)·(ff(θ'/α) − η) ⩽ S1Gen α x`. Unconditional: `H₂` itself is
not assumed here. -/
theorem wfw_pointwise (x : ℕ) {α θ' θ εH τ ε e1 w η C K : ℝ}
    (hx : 2 ≤ x) (hα : 0 < α) (hα1 : α ≤ 1) (hθ' : 0 < θ') (h2 : 2 ≤ θ' / α)
    (hε0 : 0 < ε) (hε3 : ε ≤ 1 / 3) (he10 : 0 < e1) (he1' : e1 ≤ 1 / 150)
    (hεα : θ' * ε ^ 2 ≤ α)
    (hw : Real.log w = 1 + 6 * MertensTwoSided.dimConst / e1) (hw0 : 0 < w)
    (hwz : w ≤ (x : ℝ) ^ α) (hE : boxMainErr ε e1 ≤ η / 3) (hη : 0 < η)
    (hτ0 : 0 < τ) (hτt : τ ≤ (θ - εH) / 2)
    (hlenU : ∀ μ : ℝ, τ ≤ μ → μ ≤ θ - εH - τ → ∃ m₁ n₁ : ℝ, 0 ≤ m₁ ∧ 0 ≤ n₁ ∧ m₁ + n₁ = θ' ∧
      ⌈w⌉₊ ^ ⌈w⌉₊ * lenM ((x : ℝ) ^ θ') ε ((x : ℝ) ^ m₁) ≤ ⌈(x : ℝ) ^ μ⌉₊ ∧
        lenN ε ((x : ℝ) ^ n₁) ≤ ⌈(x : ℝ) ^ (θ - εH - μ)⌉₊)
    (hC : 0 ≤ C)
    (hHx : ∀ lam : ℕ → ℝ, WellFactorableAt x (θ - εH) τ ((x : ℝ) ^ α) lam →
      |∑ d ∈ range ⌈(x : ℝ) ^ (θ - εH)⌉₊, lam d * msRemainder x d| ≤
        C * msLogWeightSum x / Real.log x ^ (2 : ℝ))
    (hK : K = (((⌊1 / ε ^ 11⌋₊ + 2) ^ ⌊1 / ε ^ 2⌋₊ : ℕ) : ℝ) * ((2 ^ ⌈w⌉₊ : ℕ) : ℝ))
    (hrem : K * (C * msLogWeightSum x / Real.log x ^ (2 : ℝ)) ≤
      η / 3 * (msLogWeightSum x * V1 (zChenGen α x))) (h6 : θ' / α ≤ 6) :
    msLogWeightSum x * V1 (zChenGen α x) *
        (2 * Real.exp Real.eulerMascheroniConstant * ChenMargin.sieveSmallF0 (θ' / α) - η) ≤
      (S1Gen α x : ℝ) := by
  have hxr : (2 : ℝ) ≤ x := by exact_mod_cast hx
  obtain ⟨m₁, n₁, hm₁, hn₁, hsplit, hlm, hln⟩ := hlenU τ le_rfl (by linarith)
  have hx1 : (1 : ℝ) < x := by linarith
  have hxp : (0 : ℝ) < x := by linarith
  set z : ℝ := (x : ℝ) ^ α with hzdef
  have hzz : zChenGen α x = z := rfl
  have hz1 : 1 < z := Real.one_lt_rpow hx1 hα
  set D : ℝ := (x : ℝ) ^ θ' with hDdef
  have hD1 : 1 < D := Real.one_lt_rpow hx1 hθ'
  have hM1 : 1 ≤ (x : ℝ) ^ m₁ := Real.one_le_rpow hx1.le hm₁
  have hN1 : 1 ≤ (x : ℝ) ^ n₁ := Real.one_le_rpow hx1.le hn₁
  have hMN : D ≤ (x : ℝ) ^ m₁ * (x : ℝ) ^ n₁ := by
    rw [← Real.rpow_add hxp, hsplit]
  have hα2 : 2 * α ≤ θ' := by
    have := mul_le_mul_of_nonneg_right h2 hα.le
    rwa [div_mul_cancel₀ _ hα.ne'] at this
  have hzD : z ^ 2 ≤ D := by
    rw [hzdef, ← Real.rpow_natCast, ← Real.rpow_mul hxp.le]
    exact Real.rpow_le_rpow_of_exponent_le hx1.le (by push_cast; linarith)
  have hu : gridPt D ε 0 ≤ z := by
    unfold gridPt
    rw [pow_zero, mul_one, hDdef, ← Real.rpow_mul hxp.le]
    exact Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
  -- the sets
  set P := P1Gen α x with hP
  set Q₀ := P.filter (fun p : ℕ => (p : ℝ) < w) with hQ₀
  set PL := P.filter (fun p : ℕ => w ≤ (p : ℝ)) with hPLdef
  have hPmem : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ (p : ℝ) < z := fun p hp => mem_P1Gen.mp hp
  have hPL : ∀ p ∈ PL, p.Prime ∧ p ≠ 2 ∧ (p : ℝ) < z ∧ w ≤ (p : ℝ) := fun p hp =>
    let h := Finset.mem_filter.mp hp
    ⟨(hPmem p h.1).1, (hPmem p h.1).2.1, (hPmem p h.1).2.2, h.2⟩
  have hQ : ∀ p ∈ Q₀, p.Prime ∧ p ≠ 2 ∧ (p : ℝ) < w := fun p hp =>
    let h := Finset.mem_filter.mp hp
    ⟨(hPmem p h.1).1, (hPmem p h.1).2.1, h.2⟩
  have hunion : Q₀ ∪ PL = P := by
    rw [hQ₀, hPLdef]
    ext p
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      rcases lt_or_ge (p : ℝ) w with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'⟩
  have hdim := hdim_large_inst (P := P) (PL := PL) (ε₁ := e1) (w := w)
    (fun p hp => ⟨(hPmem p hp).1, (hPmem p hp).2.1⟩) he10 (he1'.trans (by norm_num)) hw hw0
    (filter_subset _ _) (fun p hp => (Finset.mem_filter.mp hp).2)
  have hsieve := presift_sieve_lower x hD1 hε0 hε3 hPL hQ hwz hz1 hzD hM1 hN1 hMN hu he10.le he1' hdim
  rw [hunion] at hsieve
  -- the main term identity
  have hPLz : ∀ p ∈ PL, (p : ℝ) < z := fun p hp => (hPL p hp).2.2.1
  have hmain : LinearSieve.sieveV gInst Q₀ * Vb PL gInst z = V1 (zChenGen α x) := by
    rw [LinearSieveMain.Vb_eq_prod hPLz]
    have h1 := LinearSieveProof.sieveV_filter_mul gInst P w
    have h2 : LinearSieve.sieveV gInst P = V1 (zChenGen α x) := sieveV_P1Gen α x
    exact h1.trans h2
  have hs : Real.log D / Real.log z = θ' / α := by
    rw [hDdef, hzdef, Real.log_rpow hxp, Real.log_rpow hxp,
      mul_div_mul_right _ _ (Real.log_pos hx1).ne']
  rw [hs, LinearSieveConst.ff_eq_sieveSmallF0 h2 h6] at hsieve
  -- the remainder
  obtain ⟨hprod, hcard⟩ := prod_le_const (Q₀ := Q₀) (w := w) fun p hp => (hQ p hp).2.2
  have hX := IwaniecSieve.msLogWeightSum_nonneg x
  have hlogp : 0 < Real.log x ^ (2 : ℝ) := Real.rpow_pos_of_pos (Real.log_pos hx1) _
  have hB : 0 ≤ C * msLogWeightSum x / Real.log x ^ (2 : ℝ) :=
    div_nonneg (mul_nonneg hC hX) hlogp.le
  have hlenU' : ∀ μ : ℝ, τ ≤ μ → μ ≤ θ - εH - τ → ∃ M N : ℝ, 1 ≤ M ∧ 1 ≤ N ∧ D ≤ M * N ∧
      (∏ p ∈ Q₀, p) * lenM D ε M ≤ ⌈(x : ℝ) ^ μ⌉₊ ∧ lenN ε N ≤ ⌈(x : ℝ) ^ (θ - εH - μ)⌉₊ := by
    intro μ h1 h2
    obtain ⟨m', n', hm', hn', hs', hl1, hl2⟩ := hlenU μ h1 h2
    refine ⟨(x : ℝ) ^ m', (x : ℝ) ^ n', Real.one_le_rpow hx1.le hm', Real.one_le_rpow hx1.le hn',
      ?_, (Nat.mul_le_mul_right _ hprod).trans hl1, hl2⟩
    rw [hDdef, ← Real.rpow_add hxp, hs']
  have hrl := presift_remainder_le_wf x (by omega) (hD1) hε0 (by linarith) hPL hQ hwz hzD hM1 hN1
    hMN (μ₀ := τ) le_rfl (by linarith) hlenU' ((Nat.mul_le_mul_right _ hprod).trans hlm) hln hB hHx
  have hcast : ((2 ^ Q₀.card : ℕ) : ℝ) ≤ ((2 ^ ⌈w⌉₊ : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.pow_le_pow_right two_pos hcard)
  have hREM : |∑ σ ∈ sigSet D ε PL, ∑ T ∈ Q₀.powerset,
        bilinearRemainder x ((∏ p ∈ Q₀, p) * lenM D ε ((x : ℝ) ^ m₁)) (lenN ε ((x : ℝ) ^ n₁))
          (shiftCoef (∏ p ∈ T, p) ((-1 : ℝ) ^ T.card)
            (coefA D ε ((x : ℝ) ^ m₁) ((x : ℝ) ^ n₁) PL (lamLow D ε) σ))
          (coefB D ε ((x : ℝ) ^ m₁) ((x : ℝ) ^ n₁) PL σ)| ≤
      K * (C * msLogWeightSum x / Real.log x ^ (2 : ℝ)) := by
    refine hrl.trans ?_
    rw [hK]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcast (by positivity)) hB
  -- assemble
  have hV1 : 0 ≤ V1 (zChenGen α x) :=
    (div_nonneg MertensTwoSided.vConst_pos.le (Real.log_pos hx1).le).trans
      (PsiQ2.ChenDyadic8.V1_zChenGen_ge hα hα1 hx)
  have hXV : 0 ≤ msLogWeightSum x * V1 (zChenGen α x) := mul_nonneg hX hV1
  rw [← siftedSum_seqA_gen α x, ← hP]
  generalize hRdef : (∑ σ ∈ sigSet D ε PL, ∑ T ∈ Q₀.powerset,
        bilinearRemainder x ((∏ p ∈ Q₀, p) * lenM D ε ((x : ℝ) ^ m₁)) (lenN ε ((x : ℝ) ^ n₁))
          (shiftCoef (∏ p ∈ T, p) ((-1 : ℝ) ^ T.card)
            (coefA D ε ((x : ℝ) ^ m₁) ((x : ℝ) ^ n₁) PL (lamLow D ε) σ))
          (coefB D ε ((x : ℝ) ^ m₁) ((x : ℝ) ^ n₁) PL σ)) = R at hsieve hREM
  have hneg := neg_abs_le R
  have hmul : msLogWeightSum x * LinearSieve.sieveV gInst Q₀ *
      (Vb PL gInst z * (2 * Real.exp Real.eulerMascheroniConstant *
        ChenMargin.sieveSmallF0 (θ' / α) - boxMainErr ε e1)) =
      msLogWeightSum x * V1 (zChenGen α x) *
        (2 * Real.exp Real.eulerMascheroniConstant * ChenMargin.sieveSmallF0 (θ' / α) -
          boxMainErr ε e1) := by
    rw [← hmain]; ring
  rw [hmul] at hsieve
  have hEb := mul_le_mul_of_nonneg_left hE hXV
  generalize msLogWeightSum x * V1 (zChenGen α x) = XV at hXV hEb hsieve hrem ⊢
  generalize 2 * Real.exp Real.eulerMascheroniConstant * ChenMargin.sieveSmallF0 (θ' / α) = F at hsieve ⊢
  generalize boxMainErr ε e1 = E at hsieve hEb hE
  have e1 : XV * (F - E) = XV * F - XV * E := by ring
  have e2 : XV * (F - η) = XV * F - XV * η := by ring
  have e3 : XV * (η / 3) = η / 3 * XV := by ring
  rw [e1] at hsieve
  rw [e2]
  have hpos := mul_nonneg hη.le hXV
  linarith

end WellFactorableWeightsChain

end PsiQ2
