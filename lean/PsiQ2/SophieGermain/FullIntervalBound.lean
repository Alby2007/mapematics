import PsiQ2.SophieGermain.BrunTitchmarshExplicit
import PsiQ2.SophieGermain.SurvivorStructure

/-!
# The full population with a companion factor in a dyadic interval

Unlike the survivor-restricted bounds of Brief 31, the count in this file has
no small-prime survivor condition.  Its natural upper scale is therefore
`x/log x`, not `x/(log x)^2`.
-/

noncomputable section

open Finset

namespace PsiQ2

/-- Prime inputs `n ≤ x` for which some prime `ℓ ∈ (x^α, x^β]` divides the
companion `2n + 1`.  There is deliberately no survivor condition. -/
noncomputable def sgFactorIntervalCount (x : ℕ) (α β : ℝ) : ℕ := by
  classical
  exact ((Finset.Icc 0 x).filter fun n =>
    n.Prime ∧ ∃ ℓ ∈ sgPrimePowerInterval x α β, ℓ ∣ 2 * n + 1).card

/-- Union bound over the possible large companion primes. -/
theorem sgFactorIntervalCount_le_sum_primeCountingAP
    (x : ℕ) (α β : ℝ) :
    sgFactorIntervalCount x α β ≤
      ∑ ℓ ∈ sgPrimePowerInterval x α β,
        primeCountingAP x ℓ (sgCompanionResidue ℓ) := by
  classical
  let P : Finset ℕ := sgPrimePowerInterval x α β
  let A : ℕ → Finset ℕ := fun ℓ =>
    (Finset.Icc 0 x).filter fun n =>
      n.Prime ∧ n ≡ sgCompanionResidue ℓ [MOD ℓ]
  let T : Finset ℕ := (Finset.Icc 0 x).filter fun n =>
    n.Prime ∧ ∃ ℓ ∈ P, ℓ ∣ 2 * n + 1
  have hT_subset : T ⊆ P.biUnion A := by
    intro n hn
    have hnT := Finset.mem_filter.mp hn
    rcases hnT with ⟨hnIcc, hp, ℓ, hℓP, hℓdvd⟩
    have hℓprime : ℓ.Prime := prime_of_mem_sgPrimePowerInterval hℓP
    have hℓ2 : ℓ ≠ 2 := by
      intro h2
      subst ℓ
      have hd2 : 2 ∣ 2 * n + 1 := hℓdvd
      omega
    apply Finset.mem_biUnion.mpr
    refine ⟨ℓ, hℓP, ?_⟩
    apply Finset.mem_filter.mpr
    exact ⟨hnIcc, hp,
      (modEq_sgCompanionResidue_iff_dvd_two_mul_add_one ℓ n hℓprime hℓ2).mpr hℓdvd⟩
  have hcard : T.card ≤ (P.biUnion A).card := Finset.card_le_card hT_subset
  have hub : (P.biUnion A).card ≤ ∑ ℓ ∈ P, (A ℓ).card := Finset.card_biUnion_le
  have hcount : sgFactorIntervalCount x α β = T.card := rfl
  have hA : ∀ ℓ, (A ℓ).card = primeCountingAP x ℓ (sgCompanionResidue ℓ) := fun _ => rfl
  calc
    sgFactorIntervalCount x α β = T.card := hcount
    _ ≤ ∑ ℓ ∈ P, (A ℓ).card := hcard.trans hub
    _ = ∑ ℓ ∈ P, primeCountingAP x ℓ (sgCompanionResidue ℓ) :=
        Finset.sum_congr rfl fun ℓ _ => hA ℓ

/-- The canonical companion residue is nonzero modulo an odd prime. -/
theorem not_dvd_sgCompanionResidue (ℓ : ℕ) (hℓ : ℓ.Prime) (hodd : ℓ ≠ 2) :
    ¬ ℓ ∣ sgCompanionResidue ℓ := by
  have hge3 : 3 ≤ ℓ := by
    have h2 := hℓ.two_le
    omega
  dsimp [sgCompanionResidue]
  intro hdvd
  have hpos : 0 < (ℓ - 1) / 2 := by omega
  have hlt : (ℓ - 1) / 2 < ℓ := by omega
  exact not_lt_of_ge (Nat.le_of_dvd hpos hdvd) hlt

/-- Interval membership gives the pointwise real power bound `ℓ ≤ x^β`. -/
theorem mem_sgPrimePowerInterval_cast_le_rpow
    {x ℓ : ℕ} {α β : ℝ} (hℓ : ℓ ∈ sgPrimePowerInterval x α β) :
    (ℓ : ℝ) ≤ (x : ℝ) ^ β := by
  have hmem := (Finset.mem_filter.mp hℓ).1
  have hlt : ℓ < ⌊((x : ℝ) ^ β)⌋₊ + 1 := (Finset.mem_Ico.mp hmem).2
  have hlefloor : ℓ ≤ ⌊((x : ℝ) ^ β)⌋₊ := Nat.le_of_lt_succ hlt
  have hlefloorreal : (ℓ : ℝ) ≤ ⌊((x : ℝ) ^ β)⌋₊ := by exact_mod_cast hlefloor
  exact hlefloorreal.trans
    (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg x) β))

/-- If `ℓ ≤ x^β`, the logarithm of `x/ℓ` is at least `(1-β) log x`. -/
theorem log_div_ge_one_sub_mul_log_of_le_rpow
    {x ℓ : ℕ} {β : ℝ} (hx : 0 < (x : ℝ)) (hℓpos : 0 < (ℓ : ℝ))
    (hle : (ℓ : ℝ) ≤ (x : ℝ) ^ β) :
    (1 - β) * Real.log (x : ℝ) ≤ Real.log ((x : ℝ) / ℓ) := by
  have hrpowpos : 0 < (x : ℝ) ^ β := Real.rpow_pos_of_pos hx β
  have hdiv := div_le_div_of_nonneg_left (Nat.cast_nonneg x) hℓpos hle
  have hpoweq : (x : ℝ) ^ (1 - β) = (x : ℝ) / (x : ℝ) ^ β := by
    rw [Real.rpow_sub hx 1 β, Real.rpow_one]
  have hlower : (x : ℝ) ^ (1 - β) ≤ (x : ℝ) / ℓ := by
    rw [hpoweq]
    exact hdiv
  have hlogle := Real.log_le_log (Real.rpow_pos_of_pos hx (1 - β)) hlower
  rwa [Real.log_rpow hx] at hlogle


/-- The power form of the quotient lower bound used both for the input
threshold and for the logarithmic denominator comparison. -/
theorem rpow_one_sub_le_div_of_le_rpow
    {x ℓ : ℕ} {β : ℝ} (hx : 0 < (x : ℝ)) (hℓpos : 0 < (ℓ : ℝ))
    (hle : (ℓ : ℝ) ≤ (x : ℝ) ^ β) :
    (x : ℝ) ^ (1 - β) ≤ (x : ℝ) / ℓ := by
  have hdiv := div_le_div_of_nonneg_left (Nat.cast_nonneg x) hℓpos hle
  have hpoweq : (x : ℝ) ^ (1 - β) = (x : ℝ) / (x : ℝ) ^ β := by
    rw [Real.rpow_sub hx 1 β, Real.rpow_one]
  rw [hpoweq]
  exact hdiv

/-- Pointwise Brun--Titchmarsh bound for the canonical companion progression,
already uniformized to the full `log x` denominator and inverted from
`ℓ - 1` to `2/ℓ`. -/
theorem primeCountingAP_sgCompanion_le_width_pointwise
    (x ℓ : ℕ) {β : ℝ} (hℓ : ℓ.Prime) (hodd : ℓ ≠ 2)
    (hyBT : (brunTitchmarshY0 : ℝ) ≤ (x : ℝ) / ℓ)
    (hloglower : (1 - β) * Real.log (x : ℝ) ≤ Real.log ((x : ℝ) / ℓ))
    (hβ : β ≤ 1 / 2) (hxlogpos : 0 < Real.log (x : ℝ)) :
    (primeCountingAP x ℓ (sgCompanionResidue ℓ) : ℝ) ≤
      ((52 / (1 - β)) * (x : ℝ)) / ((ℓ : ℝ) * Real.log (x : ℝ)) := by
  let fac : ℝ := (ℓ : ℝ) - 1
  let Lx : ℝ := Real.log (x : ℝ)
  let Lq : ℝ := Real.log ((x : ℝ) / ℓ)
  have ha := not_dvd_sgCompanionResidue ℓ hℓ hodd
  have hbt0 := primeCountingAP_le_twentySix x ℓ (sgCompanionResidue ℓ)
    hℓ hodd ha hyBT
  have hℓge3 : 3 ≤ ℓ := by
    have h2 := hℓ.two_le
    omega
  have hfaccast : (((ℓ - 1 : ℕ) : ℝ)) = fac := by
    dsimp [fac]
    rw [Nat.cast_sub (by omega : 1 ≤ ℓ)]
    norm_num
  rw [hfaccast] at hbt0
  have hbt : (primeCountingAP x ℓ (sgCompanionResidue ℓ) : ℝ) ≤
      26 * (x : ℝ) / (fac * Lq) := by
    dsimp [Lq]
    exact hbt0
  have hfacpos : 0 < fac := by
    dsimp [fac]
    have h2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast (by omega : 2 ≤ ℓ)
    linarith
  have hcomppos : 0 < 1 - β := by linarith
  have hloglower' : (1 - β) * Lx ≤ Lq := by
    dsimp [Lx, Lq]
    exact hloglower
  have hscalefac0 := mul_le_mul_of_nonneg_left hloglower' hfacpos.le
  have hscalefac : fac * ((1 - β) * Lx) ≤ fac * Lq := by
    convert hscalefac0 using 1
  have hden0pos : 0 < fac * ((1 - β) * Lx) := by positivity
  have hnum1nonneg : 0 ≤ 26 * (x : ℝ) := by positivity
  have hdiv0 := div_le_div_of_nonneg_left hnum1nonneg hden0pos hscalefac
  have hcompne : (1 - β) ≠ 0 := ne_of_gt hcomppos
  have hfacne : fac ≠ 0 := ne_of_gt hfacpos
  have hLxpos : 0 < Lx := by
    dsimp [Lx]
    exact hxlogpos
  have hLxne : Lx ≠ 0 := ne_of_gt hLxpos
  have hstage1eq : 26 * (x : ℝ) / (fac * ((1 - β) * Lx)) =
      ((26 / (1 - β)) * (x : ℝ)) / (fac * Lx) := by
    field_simp [hcompne, hfacne, hLxne]
  have hstage1 : (primeCountingAP x ℓ (sgCompanionResidue ℓ) : ℝ) ≤
      ((26 / (1 - β)) * (x : ℝ)) / (fac * Lx) := by
    calc
      (primeCountingAP x ℓ (sgCompanionResidue ℓ) : ℝ) ≤
          26 * (x : ℝ) / (fac * Lq) := hbt
      _ ≤ 26 * (x : ℝ) / (fac * ((1 - β) * Lx)) := hdiv0
      _ = ((26 / (1 - β)) * (x : ℝ)) / (fac * Lx) := hstage1eq
  have hℓreal3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓge3
  have hhalfle : (ℓ : ℝ) / 2 ≤ fac := by
    dsimp [fac]
    linarith
  have hdenle : ((ℓ : ℝ) / 2) * Lx ≤ fac * Lx :=
    mul_le_mul_of_nonneg_right hhalfle hLxpos.le
  let A : ℝ := (26 / (1 - β)) * (x : ℝ)
  have hAnonneg : 0 ≤ A := by
    dsimp [A]
    positivity
  have hhalfdenpos : 0 < ((ℓ : ℝ) / 2) * Lx := by positivity
  have hdiv2 := div_le_div_of_nonneg_left hAnonneg hhalfdenpos hdenle
  have hstage2eq : A / (((ℓ : ℝ) / 2) * Lx) =
      ((52 / (1 - β)) * (x : ℝ)) / ((ℓ : ℝ) * Lx) := by
    dsimp [A]
    field_simp [hcompne, hLxne]
    ring
  calc
    (primeCountingAP x ℓ (sgCompanionResidue ℓ) : ℝ) ≤ A / (fac * Lx) := hstage1
    _ ≤ A / (((ℓ : ℝ) / 2) * Lx) := hdiv2
    _ = ((52 / (1 - β)) * (x : ℝ)) / ((ℓ : ℝ) * Real.log (x : ℝ)) := by
      dsimp [Lx]
      exact hstage2eq

end PsiQ2

