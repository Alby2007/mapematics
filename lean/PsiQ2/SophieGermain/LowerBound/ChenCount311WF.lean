import PsiQ2.SophieGermain.LowerBound.WellFactorableWeightsChain
import PsiQ2.SophieGermain.LowerBound.ChenCount311

/-!
# Brief 113, WS3: the `3/11` count from the well-factorable-weights hypothesis `H₂`

**New file; no frozen declaration is edited.** `chenCount311_lower_of_bounded` (Brief 112) takes
`wellFactorableLevelBounded_obligation (29/50)` (`H₁`: arbitrary coefficients at one split). This
file re-derives the same count from `wellFactorableWeights_obligation (29/50)` (`H₂`), which asks
only for the bound on the sums `Σ_d λ(d) r(𝒜_x, d)` of **well-factorable weights**. The sieve's
own remainder is such a sum (`WellFactorableWeightsChain`: the pieces of the presifted lower
weights factor at every split of a window). Since `H₁ ⇒ H₂`, this theorem rests on the weaker of
the two.

**What changed, exactly.** The chain is Brief 112's, with the single use of the hypothesis
replaced: `hH εH hεH0 hεHθ` now returns a margin `τ` instead of a split exponent `μ`, and the
pointwise step is `wfw_pointwise` (the remainder bound is `presift_remainder_le_wf`). Every lemma
that does not mention the hypothesis is reused by name.

**Conditional.** The headlines `chenCount311_lower_of_wf` and `chenCount311_lower_of_wf_omega`
assume `wellFactorableWeights_obligation (29/50)`, which is **open**: nothing here proves it, and
it is not covered by a published theorem (the fixed-class level is `4/7 < 29/50`; notes §68.1).
The count is not unconditional (the unconditional exponent is `13/96`), and is not evidence
toward the Sophie Germain conjecture.
-/

namespace PsiQ2.ChenCount311WF

open Finset Filter Real LinearSieve IwaniecWeights IwaniecSplit IwaniecMain ChenMainTerms
  ChenPositiveCount WellFactorableHyp MertensPowerRange ChenParamsGen ChenMainTermsGen
  IwaniecInstance ChenMainTermsWF PsiQ2.ChenAssemblyL PsiQ2.ChenCount311
  PsiQ2.SwitchedDistributionGen PsiQ2.ChenMarginLevel PsiQ2.WellFactorableWeightsChain
open LinearSieveMain (Vb)

/-- **The main term `S₁` from Iwaniec's sieve at a level `θ' < θ`, conditional on `H₂`.**
`chenMainGenWF_lower_bounded` with `wellFactorableWeights_obligation θ` as the premise: the
sieve's pieces are well factorable weights (`piece_wf`), and `H₂` bounds the sum of their
remainders. **Conditional**: `hH` is open. A lower bound for a sifted sum, not a count of Sophie
Germain primes. -/
theorem chenMainGenWFW_lower {θ : ℝ} (hH : wellFactorableWeights_obligation θ) {θ' α : ℝ}
    (hθ' : θ' < θ) (hα : 0 < α) (hα1 : α ≤ 1) (h2 : 2 ≤ θ' / α) (h6 : θ' / α ≤ 6) :
    ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      msLogWeightSum x * V1 (zChenGen α x) *
        (2 * Real.exp Real.eulerMascheroniConstant *
          ChenMargin.sieveSmallF0 (θ' / α) - η) ≤ (S1Gen α x : ℝ) := by
  intro η hη
  have hα2 : 2 * α ≤ θ' := by
    have := mul_le_mul_of_nonneg_right h2 hα.le
    rwa [div_mul_cancel₀ _ hα.ne'] at this
  have hθ'0 : 0 < θ' := by linarith
  set εH : ℝ := (θ - θ') / 2 with hεH
  have hεH0 : 0 < εH := by rw [hεH]; linarith
  obtain ⟨τ, hτ0, hτt, hHA⟩ := hH εH hεH0 (by rw [hεH]; linarith)
  obtain ⟨C, hC0, x₀, hx₀⟩ := hHA 2 (by norm_num)
  have hκ0 : 0 < min τ εH / 4 := by positivity
  have hm1 : min τ εH ≤ τ := min_le_left _ _
  have hm2 : min τ εH ≤ εH := min_le_right _ _
  have hc0 : 0 < min (min τ εH / (4 * θ')) (α / θ') := by positivity
  obtain ⟨ε, hε0, hε3, hεc, e10, he10, he10', hE⟩ :=
    boxMainError_small_cap (η₀ := η / 3) (c := min (min τ εH / (4 * θ')) (α / θ'))
      (by positivity) hc0
  have hεc1 : ε ≤ min τ εH / (4 * θ') := hεc.trans (min_le_left _ _)
  have hεc2 : ε ≤ α / θ' := hεc.trans (min_le_right _ _)
  have hεθ : θ' * ε ≤ min τ εH / 4 := by
    have := (le_div_iff₀ (by positivity : 0 < 4 * θ')).mp hεc1
    linarith
  have hεα' : θ' * ε ≤ α := by
    have := (le_div_iff₀ hθ'0).mp hεc2
    linarith
  have hε1 : ε ≤ 1 := by linarith
  have hεα : θ' * ε ^ 2 ≤ α := by
    have : ε ^ 2 ≤ ε := by nlinarith
    nlinarith
  have hηe : eta ε ≤ ε := by
    unfold eta
    exact pow_le_of_le_one hε0.le hε1 (by norm_num)
  have hηe0 : 0 ≤ eta ε := by unfold eta; positivity
  have hθη : θ' * eta ε ≤ θ' * ε := mul_le_mul_of_nonneg_left hηe hθ'0.le
  -- the small primes
  set w : ℝ := Real.exp (1 + 6 * MertensTwoSided.dimConst / e10) with hwdef
  have hw : Real.log w = 1 + 6 * MertensTwoSided.dimConst / e10 := Real.log_exp _
  have hw0 : 0 < w := Real.exp_pos _
  have hcw1 : 1 ≤ ⌈w⌉₊ ^ ⌈w⌉₊ := Nat.one_le_pow _ _ (Nat.ceil_pos.mpr hw0)
  set K : ℝ := (((⌊1 / ε ^ 11⌋₊ + 2) ^ ⌊1 / ε ^ 2⌋₊ : ℕ) : ℝ) * ((2 ^ ⌈w⌉₊ : ℕ) : ℝ) with hKdef
  have hK0 : 0 ≤ K := by positivity
  have hwz : ∀ᶠ x : ℕ in atTop, w ≤ (x : ℝ) ^ α :=
    ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop w
  filter_upwards [eventually_ge_atTop (max x₀ 2),
    eventually_lengths_window (⌈w⌉₊ ^ ⌈w⌉₊) hcw1 (t := θ - εH) (τ := τ) (θ' := θ') (ε := ε)
      (κ := min τ εH / 4) (κ' := min τ εH / 4) hκ0 hκ0 (by linarith) (by linarith) hθ'0 hε0.le
      (by linarith)
      (by
        have : θ - εH - θ' = εH := by rw [hεH]; ring
        nlinarith),
    hwz, eventually_rem_small hK0 hC0.le (div_pos hη (by norm_num : (0 : ℝ) < 3)) hα hα1]
    with x hx hlen hwzx hrem
  have hx2 : 2 ≤ x := (le_max_right _ _).trans hx
  have hxr : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  have hzle : (x : ℝ) ^ α ≤ (x : ℝ) ^ ((θ - εH) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hxr (by rw [hεH]; linarith)
  exact wfw_pointwise x hx2 hα hα1 hθ'0 h2 hε0 hε3 he10 he10' hεα hw hw0 hwzx
    (hE e10 he10.le le_rfl) hη hτ0 hτt hlen hC0.le
    (fun lam hl => hx₀ x ((le_max_left _ _).trans hx) _ hzle lam hl) hKdef hrem h6

/-- **The instance at `α = 3/11`, `θ' = 577/1000`**, from `H₂` at `29/50`.
Conditional on `hH`, which is open. -/
theorem chenMain311WFW_lower (hH : wellFactorableWeights_obligation (29 / 50)) :
    ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      msLogWeightSum x * V1 (zChenGen (3 / 11) x) *
        (2 * Real.exp Real.eulerMascheroniConstant * ChenMargin.sieveSmallF0 (6347 / 3000) - η) ≤
      (S1Gen (3 / 11) x : ℝ) := by
  have h := chenMainGenWFW_lower hH (θ' := 577 / 1000) (α := 3 / 11) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rwa [show (577 / 1000 : ℝ) / (3 / 11) = 6347 / 3000 by norm_num] at h

open scoped Classical in
/-- **The `3/11` diagonal count, conditional on `H₂` and on a margin premise**:
`chenCount311_lower_of_margin` with `wellFactorableWeights_obligation (29/50)`. -/
theorem chenCount311_lower_of_margin_wf
    (hH : wellFactorableWeights_obligation (29 / 50))
    (D₁ : ℝ) (hD : 0 ≤ D₁)
    (hmass : ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      (switchedWGen (3 / 11) (3 / 11) 1 x : ℝ) ≤ (D₁ + η) * (2 * x / Real.log x))
    {c : ℝ} (hc : 0 < c) (hm : c ≤ chenMarginDiagL (3 / 11) (579 / 1000) D₁) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      c / (1 / 100) * (PsiQ2.MertensTwoSided.vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600) *
          (X : ℝ) / Real.log X ^ 2 ≤
        (((Finset.Ioc X (2 * X)).filter fun p =>
            p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
            ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((3 : ℝ) / 11) ≤ r).card : ℝ) := by
  refine chenCountDiagL_lower_of linearSieve_proved siegelWalfisz_proved (α := 3 / 11)
    (θ₁ := 579 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ D₁ hD hmass
    hc hm
  exact chenMainGenWFW_lower hH (θ' := 579 / 1000) (α := 3 / 11) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

open scoped Classical in
/-- **The count at `X^{3/11}`, conditional on `H = wellFactorableWeights_obligation (29/50)`**
(open; not known for the class `−2̄ mod q`): for all large `X`,
`vConst·(2e^γ)/1600 · X/(log X)² ⩽ #{p ∈ (X, 2X] : p prime, 2p + 1 has at most two prime
factors, every prime factor of 2p + 1 is ⩾ X^{3/11}}`. The conclusion is exactly that of
`chenCount311_lower_of`. Not unconditional; not evidence toward the Sophie Germain
conjecture. -/
theorem chenCount311_lower_of_wf (hH : wellFactorableWeights_obligation (29 / 50)) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      PsiQ2.MertensTwoSided.vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600 * (X : ℝ) / Real.log X ^ 2 ≤
        (((Finset.Ioc X (2 * X)).filter fun p =>
            p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
            ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((3 : ℝ) / 11) ≤ r).card : ℝ) := by
  obtain ⟨X₀, h⟩ := chenCount311_lower_of_margin_wf hH PsiQ2.SwitchedGrid311.switchedDensity311
    PsiQ2.SwitchedGrid311.switchedDensity311_nonneg
    PsiQ2.SwitchedGrid311.switchedMass311_le_proved (c := 1 / 100) (by norm_num)
    PsiQ2.ChenMargin311.chenMargin311_ge
  refine ⟨X₀, fun X hX => le_trans (le_of_eq ?_) (h X hX)⟩
  rw [show (1 / 100 : ℝ) / (1 / 100) = 1 by norm_num, one_mul]

open scoped Classical in
/-- **The same, with multiplicity in the statement**, exactly the conclusion of
`chenCount311_lower_of_omega`. Conditional on `H₂` exactly as
`chenCount311_lower_of_wf`. -/
theorem chenCount311_lower_of_wf_omega
    (hH : wellFactorableWeights_obligation (29 / 50)) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      PsiQ2.MertensTwoSided.vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600 * (X : ℝ) / Real.log X ^ 2 ≤
        (((Finset.Ioc X (2 * X)).filter fun p =>
            p.Prime ∧ (2 * p + 1 ≠ 0 ∧ (2 * p + 1).primeFactorsList.length ≤ 2) ∧
            ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((3 : ℝ) / 11) ≤ r).card : ℝ) := by
  obtain ⟨X₀, h⟩ := chenCount311_lower_of_wf hH
  refine ⟨X₀, fun X hX => le_trans (h X hX) ?_⟩
  have hsub : ((Finset.Ioc X (2 * X)).filter fun p =>
        p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
        ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((3 : ℝ) / 11) ≤ r) ⊆
      ((Finset.Ioc X (2 * X)).filter fun p =>
        p.Prime ∧ (2 * p + 1 ≠ 0 ∧ (2 * p + 1).primeFactorsList.length ≤ 2) ∧
        ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((3 : ℝ) / 11) ≤ r) := fun p hp => by
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩
  exact Nat.cast_le.mpr (card_le_card hsub)

end PsiQ2.ChenCount311WF
