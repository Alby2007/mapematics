import PsiQ2.SophieGermain.LowerBound.ChenParamsGen
import PsiQ2.SophieGermain.LowerBound.LinearSieveProof
import PsiQ2.Analytic.SiegelWalfiszPi

/-!
# Brief 98, WS2: the main term `S₁` for a general sifting exponent

**Conditional file.** `chenMainGen_lower` assumes `linearSieve_obligation` (GSM 203 p. 202)
and `siegelWalfisz_obligation`, as the frozen `chenMain_lower` does. The instances
`chenMain8_lower_proved` and `chenMainGen_lower_proved` discharge both with
`linearSieve_proved` and `siegelWalfisz_proved`.

`S1Gen α x` counts the primes `p ∈ (x, 2x]` with no odd prime factor of `2p + 1` below
`x^α`. The lower linear sieve at level `x^θ`, `θ = 499/1000`, sifting level `x^α`, gives
`X₁·V₁(x^α)·(2e^γ f₀(θ/α) − η) ⩽ S1Gen α x` for `2 ⩽ θ/α ⩽ 6`. The proof is Brief 74's,
with `z = x^{1/10}` replaced by `x^α`; the instance data (the sequence, the densities, the
remainders) are reused from `ChenMainTerms.lean` unchanged.

`chenMainGen_tenth` recovers the frozen `chenMain_lower` at `α = 1/10`, as a check.
A standard textbook step; it is not a positive Chen-weighted count, and says nothing
about Sophie Germain primes.
-/

namespace PsiQ2.ChenMainTermsGen

open Finset Filter Real PsiQ2.LinearSieve PsiQ2.MertensPowerRange PsiQ2.ChenPositiveCount
  PsiQ2.MertensTwoSided PsiQ2.ChenMainTerms PsiQ2.ChenParamsGen

/-- **`S₁` for a general sifting exponent**: the primes `p ∈ (x, 2x]` with no odd prime
factor of `2p + 1` below `x^α`. -/
noncomputable def S1Gen (α : ℝ) (x : ℕ) : ℕ :=
  ((primesIn x).filter fun p => ∀ q ∈ P1Gen α x, ¬ q ∣ 2 * p + 1).card

theorem S1Gen_tenth : S1Gen (1 / 10) = S1 := rfl

theorem siftedSum_seqA_gen (α : ℝ) (x : ℕ) :
    LinearSieve.siftedSum (seqA x) (NChen x) (P1Gen α x) = (S1Gen α x : ℝ) := by
  unfold LinearSieve.siftedSum S1Gen; exact sum_seqA_filter x (fun n => ∀ p ∈ P1Gen α x, ¬ p ∣ n)

theorem sieveV_P1Gen (α : ℝ) (x : ℕ) : sieveV gInst (P1Gen α x) = V1 (zChenGen α x) := rfl

/-- **The `S₁` family satisfies the hypotheses of the linear sieve** at `u = θ/α`,
`θ = 499/1000`, for `α > 0`, conditional on `siegelWalfisz_obligation` (Axiom 3). -/
theorem linearSieveHyp_S1Gen (hSW : siegelWalfisz_obligation) {α : ℝ} (hα : 0 < α) :
    LinearSieveHyp NChen seqA (P1Gen α) gInst msLogWeightSum (zChenGen α)
      ((499 / 1000) / α) dimConst := by
  obtain ⟨hpow, htend, hrem⟩ := size_transfer (by norm_num : (0 : ℝ) < 1 / 2) le_rfl
    msLogWeightSum_size
  have hlev : ∀ x : ℕ, zChenGen α x ^ ((499 / 1000) / α) = (x : ℝ) ^ ((499 : ℝ) / 1000) :=
    fun x => zChenGen_rpow_level hα.ne' x _
  refine ⟨fun _ _ => Nat.cast_nonneg _, ?_, ?_, dimConst_pos.le, ?_, ?_, htend, ?_, ?_⟩
  · intro x p hp
    obtain ⟨hpr, -, hlt⟩ := mem_P1Gen.mp hp
    exact ⟨hpr, hlt.le⟩
  · exact fun x p hp => gInst_mem (three_le_of_mem_oddPrimesBelow hp)
  · intro x y₁ y₂ h1 h12
    exact axiom2_inst (P1Gen α x) (fun q hq => ⟨(mem_P1Gen.mp hq).1, (mem_P1Gen.mp hq).2.1⟩)
      y₁ y₂ h1 h12
  · exact (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  · filter_upwards [hpow (499 / 1000) (by norm_num)] with x hx
    rw [hlev]; exact hx
  · intro A hA
    obtain ⟨x₀, hx₀⟩ :=
      ChenDistribution.chenRemainder_sum_le_of_siegelWalfisz hSW (A + 2) (1 / 1000)
        (by linarith) (by norm_num)
    filter_upwards [hrem A hA, eventually_ge_atTop x₀] with x hx hx0
    refine le_trans ?_ hx
    refine le_trans ?_ (hx₀ x hx0)
    have hsets : ∀ S ∈ (P1Gen α x).powerset.filter
        (fun S => ((∏ p ∈ S, p : ℕ) : ℝ) ≤ zChenGen α x ^ ((499 / 1000) / α)),
        ∀ q ∈ S, q.Prime ∧ q ≠ 2 := fun S hS q hq => by
      have := mem_P1Gen.mp ((mem_powerset.mp (mem_filter.mp hS).1) hq)
      exact ⟨this.1, this.2.1⟩
    rw [show ∑ S ∈ (P1Gen α x).powerset.filter
          (fun S => ((∏ p ∈ S, p : ℕ) : ℝ) ≤ zChenGen α x ^ ((499 / 1000) / α)),
          |sieveRemainder (seqA x) (NChen x) (msLogWeightSum x) gInst S| =
        ∑ S ∈ (P1Gen α x).powerset.filter
          (fun S => ((∏ p ∈ S, p : ℕ) : ℝ) ≤ zChenGen α x ^ ((499 / 1000) / α)),
          |msRemainder x (∏ q ∈ S, q)| from
      sum_congr rfl fun S hS => by
        rw [sieveRemainder_seqA x S fun q hq => (hsets S hS q hq).1]]
    refine sum_abs_remainder_le x _ hsets fun S hS => ?_
    have h1 := (mem_filter.mp hS).2
    rw [hlev] at h1
    have h2 : (0 : ℝ) ≤ (x : ℝ) ^ (1 / 2 - 1 / 1000 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg x) _
    rw [show (1 / 2 - 1 / 1000 : ℝ) = 499 / 1000 by norm_num] at h2 ⊢
    linarith

/-- **The main term `S₁` for a general sifting exponent, lower bound**, conditional on
`linearSieve_obligation` and `siegelWalfisz_obligation`. For `α > 0` with
`2 ⩽ θ/α ⩽ 6`, `θ = 499/1000`, and every `η > 0`, eventually
`X₁·V₁(x^α)·(2e^γ f₀(θ/α) − η) ⩽ S1Gen α x`. Not a positive Chen-weighted count. -/
theorem chenMainGen_lower (hLS : linearSieve_obligation) (hSW : siegelWalfisz_obligation)
    {α : ℝ} (hα : 0 < α) (h2 : 2 ≤ (499 / 1000) / α) (h6 : (499 / 1000) / α ≤ 6) :
    ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      msLogWeightSum x * V1 (zChenGen α x) *
        (2 * Real.exp Real.eulerMascheroniConstant *
          ChenMargin.sieveSmallF0 ((499 / 1000) / α) - η) ≤ (S1Gen α x : ℝ) := by
  intro η hη
  filter_upwards [hLS _ _ _ _ _ _ _ _ (linearSieveHyp_S1Gen hSW hα) η hη] with x hx
  have h := hx.1 h2 h6
  rwa [siftedSum_seqA_gen, sieveV_P1Gen] at h

/-- `chenMainGen_lower` with both obligations discharged (`linearSieve_proved`,
`siegelWalfisz_proved`). Unconditional. -/
theorem chenMainGen_lower_proved {α : ℝ} (hα : 0 < α) (h2 : 2 ≤ (499 / 1000) / α)
    (h6 : (499 / 1000) / α ≤ 6) :
    ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      msLogWeightSum x * V1 (zChenGen α x) *
        (2 * Real.exp Real.eulerMascheroniConstant *
          ChenMargin.sieveSmallF0 ((499 / 1000) / α) - η) ≤ (S1Gen α x : ℝ) :=
  chenMainGen_lower linearSieve_proved
    siegelWalfisz_proved hα h2 h6

/-- **The instance at `α = 1/8`** (`s = 3.992`), conditional on the obligations. -/
theorem chenMain8_lower (hLS : linearSieve_obligation) (hSW : siegelWalfisz_obligation) :
    ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      msLogWeightSum x * V1 (zChenGen (1 / 8) x) *
        (2 * Real.exp Real.eulerMascheroniConstant * ChenMargin.sieveSmallF0 (499 / 125) - η) ≤
      (S1Gen (1 / 8) x : ℝ) := by
  have h := chenMainGen_lower hLS hSW (α := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
  rwa [show (499 / 1000 : ℝ) / (1 / 8) = 499 / 125 by norm_num] at h

/-- `chenMain8_lower` with both obligations discharged. Unconditional. -/
theorem chenMain8_lower_proved :
    ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      msLogWeightSum x * V1 (zChenGen (1 / 8) x) *
        (2 * Real.exp Real.eulerMascheroniConstant * ChenMargin.sieveSmallF0 (499 / 125) - η) ≤
      (S1Gen (1 / 8) x : ℝ) :=
  chenMain8_lower linearSieve_proved siegelWalfisz_proved

/-- **Consistency**: the frozen `chenMain_lower` statement, derived from
`chenMainGen_lower` at `α = 1/10`. A check, not a replacement. -/
theorem chenMainGen_tenth (hLS : linearSieve_obligation) (hSW : siegelWalfisz_obligation) :
    ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      msLogWeightSum x * V1 (zChen x) *
        (2 * Real.exp Real.eulerMascheroniConstant * ChenMargin.sieveSmallF0 (499 / 100) - η) ≤
      (S1 x : ℝ) := by
  have h := chenMainGen_lower hLS hSW (α := 1 / 10) (by norm_num) (by norm_num) (by norm_num)
  rwa [show (499 / 1000 : ℝ) / (1 / 10) = 499 / 100 by norm_num] at h

end PsiQ2.ChenMainTermsGen
