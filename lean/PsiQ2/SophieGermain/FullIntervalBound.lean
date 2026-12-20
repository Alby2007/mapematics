import PsiQ2.SophieGermain.BrunTitchmarshExplicit
import PsiQ2.SophieGermain.SurvivorStructure
import PsiQ2.SophieGermain.SurvivorWidth
import Mathlib.Tactic

/-!
# The full population with a companion factor in a dyadic interval

Unlike the survivor-restricted bounds of Brief 31, the count in this file has
no small-prime survivor condition.  Its natural upper scale is therefore
`x/log x`, not `x/(log x)^2`.
-/

noncomputable section

open Finset
open Filter Asymptotics

/-! # The full companion-factor interval population

This file counts prime inputs `n` for which `2*n+1` has a prime factor in a
multiplicative interval `(x^α, x^β]`, with no small-prime survivor condition.
The resulting upper scale is `x/log x`, not `x/(log x)^2`: the reciprocal sum
over the interval primes is width-dependent but constant-order in `x`.  The
smaller scale in this development belongs only to the survivor-restricted
counts of Brief 31.  A matching lower bound of order `x/log x` would require
level-of-distribution input of Bombieri--Vinogradov type and is outside the
scope of this file.
-/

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


/-- The global input threshold for the full interval bound.  Since interval
primes are at most `x^(1/2)`, squaring the Brun--Titchmarsh threshold suffices
uniformly for every prime in the interval. -/
def sgFactorIntervalX0 : ℕ := brunTitchmarshY0 ^ 2

/-- Uniform verification of the Brun--Titchmarsh input threshold for a prime
in `(x^α, x^β]` when `β ≤ 1/2` and `x` is at least the squared threshold. -/
theorem brunTitchmarsh_input_of_mem_sgPrimePowerInterval
    {x ℓ : ℕ} {α β : ℝ} (hℓP : ℓ ∈ sgPrimePowerInterval x α β)
    (hx : sgFactorIntervalX0 ≤ x) (hβ : β ≤ 1 / 2) :
    (brunTitchmarshY0 : ℝ) ≤ (x : ℝ) / ℓ := by
  have hℓprime : ℓ.Prime := prime_of_mem_sgPrimePowerInterval hℓP
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓprime.pos
  have hy0pos_nat : 0 < brunTitchmarshY0 := by
    unfold brunTitchmarshY0
    positivity
  have hxposnat : 0 < x := (sq_pos_of_pos hy0pos_nat).trans_le hx
  have hxpos : (0 : ℝ) < x := by exact_mod_cast hxposnat
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by omega))
  have hleβ := mem_sgPrimePowerInterval_cast_le_rpow hℓP
  have hpowdiv := rpow_one_sub_le_div_of_le_rpow hxpos hℓpos hleβ
  have hx0real : ((brunTitchmarshY0 : ℝ) ^ 2) ≤ (x : ℝ) := by
    have hx' : brunTitchmarshY0 ^ 2 ≤ x := by
      dsimp [sgFactorIntervalX0] at hx
      exact hx
    exact_mod_cast hx'
  have hsqrty0 := Real.sqrt_le_sqrt hx0real
  rw [Real.sqrt_sq (Nat.cast_nonneg brunTitchmarshY0)] at hsqrty0
  have hexphalf : (1 / 2 : ℝ) ≤ 1 - β := by linarith
  have hpowhalf : (x : ℝ) ^ (1 / 2 : ℝ) ≤ (x : ℝ) ^ (1 - β) :=
    Real.rpow_le_rpow_of_exponent_le hx1 hexphalf
  calc
    (brunTitchmarshY0 : ℝ) ≤ Real.sqrt (x : ℝ) := hsqrty0
    _ = (x : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (x : ℝ)
    _ ≤ (x : ℝ) ^ (1 - β) := hpowhalf
    _ ≤ (x : ℝ) / ℓ := hpowdiv


/-- Sum the pointwise companion-progression bounds over the prime interval.
The reciprocal sum is left unevaluated for the explicit upper Mertens input. -/
theorem sgFactorIntervalCount_le_width_factor_mul_sum_inv
    (x M : ℕ) {α β : ℝ}
    (hM : 19 ≤ M) (hMα : (1 : ℝ) / M < α) (_hαβ : α < β) (hβ : β ≤ 1 / 2)
    (hxBT : sgFactorIntervalX0 ≤ x) (hxW : sgWidthX0 M ≤ x) :
    (sgFactorIntervalCount x α β : ℝ) ≤
      (((52 / (1 - β)) * (x : ℝ)) / Real.log (x : ℝ)) *
        ∑ ℓ ∈ sgPrimePowerInterval x α β, (1 : ℝ) / ℓ := by
  classical
  let P : Finset ℕ := sgPrimePowerInterval x α β
  let Lx : ℝ := Real.log (x : ℝ)
  let C : ℝ := 52 / (1 - β)
  have hy0two : 2 ≤ brunTitchmarshY0 := by
    unfold brunTitchmarshY0
    norm_num
  have hfourx0 : 4 ≤ sgFactorIntervalX0 := by
    have hpow : 2 ^ 2 ≤ brunTitchmarshY0 ^ 2 := Nat.pow_le_pow_left hy0two 2
    dsimp [sgFactorIntervalX0]
    omega
  have hxnat1 : 1 < x := by omega
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hx1real : (1 : ℝ) < x := by exact_mod_cast hxnat1
  have hxlogpos : 0 < Real.log (x : ℝ) := Real.log_pos hx1real
  have hlower : 2 ≤ (x : ℝ) ^ α := two_le_rpow_width_alpha hM hMα hxW
  have hnat := sgFactorIntervalCount_le_sum_primeCountingAP x α β
  have hnatreal : (sgFactorIntervalCount x α β : ℝ) ≤
      ∑ ℓ ∈ P, (primeCountingAP x ℓ (sgCompanionResidue ℓ) : ℝ) := by
    exact_mod_cast hnat
  have hpointsum :
      (∑ ℓ ∈ P, (primeCountingAP x ℓ (sgCompanionResidue ℓ) : ℝ)) ≤
        ∑ ℓ ∈ P, ((C * (x : ℝ)) / ((ℓ : ℝ) * Lx)) := by
    refine Finset.sum_le_sum fun ℓ hℓP => ?_
    have hℓprime : ℓ.Prime := prime_of_mem_sgPrimePowerInterval hℓP
    have hmem := (Finset.mem_filter.mp hℓP).1
    have hlowmem : ⌊((x : ℝ) ^ α)⌋₊ + 1 ≤ ℓ := (Finset.mem_Ico.mp hmem).1
    have hfloor2 : 2 ≤ ⌊((x : ℝ) ^ α)⌋₊ := Nat.le_floor hlower
    have hℓge3 : 3 ≤ ℓ := by omega
    have hℓne2 : ℓ ≠ 2 := by omega
    have hyBT := brunTitchmarsh_input_of_mem_sgPrimePowerInterval hℓP hxBT hβ
    have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓprime.pos
    have hleβ := mem_sgPrimePowerInterval_cast_le_rpow hℓP
    have hloglower := log_div_ge_one_sub_mul_log_of_le_rpow hxpos hℓpos hleβ
    have hpw := primeCountingAP_sgCompanion_le_width_pointwise x ℓ hℓprime hℓne2
      hyBT hloglower hβ hxlogpos
    dsimp [C, Lx]
    exact hpw
  have hsumfactor :
      (∑ ℓ ∈ P, ((C * (x : ℝ)) / ((ℓ : ℝ) * Lx))) =
        ((C * (x : ℝ)) / Lx) * ∑ ℓ ∈ P, (1 : ℝ) / ℓ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    ring
  calc
    (sgFactorIntervalCount x α β : ℝ) ≤
        ∑ ℓ ∈ P, (primeCountingAP x ℓ (sgCompanionResidue ℓ) : ℝ) := hnatreal
    _ ≤ ∑ ℓ ∈ P, ((C * (x : ℝ)) / ((ℓ : ℝ) * Lx)) := hpointsum
    _ = ((C * (x : ℝ)) / Lx) * ∑ ℓ ∈ P, (1 : ℝ) / ℓ := hsumfactor
    _ = (((52 / (1 - β)) * (x : ℝ)) / Real.log (x : ℝ)) *
          ∑ ℓ ∈ sgPrimePowerInterval x α β, (1 : ℝ) / ℓ := by
        dsimp [C, Lx, P]


/-- The full-population companion-factor interval bound.  Here `M` is an
explicit integer witnessing the logarithmic lower endpoint scale; the cutoff
is the larger of the Brun--Titchmarsh threshold and the width-adapted
Mertens threshold.  This bound is on the true `x/log x` scale for the full
population; the sharper `x/(log x)^2` scale applies only after imposing the
small-prime survivor condition. -/
theorem sgFactorIntervalCount_le_width_witness
    (x M : ℕ) {α β : ℝ} (hα : 0 < α)
    (hM : 19 ≤ M) (hMα : (1 : ℝ) / M < α) (hαβ : α < β) (hβ : β ≤ 1 / 2)
    (hx : max sgFactorIntervalX0 (sgWidthX0 M) ≤ x) :
    (sgFactorIntervalCount x α β : ℝ) ≤
      ((416 / (1 - β)) * ((x : ℝ) / Real.log (x : ℝ))) *
        (Real.log (β / α) + 1 / (α * Real.log (x : ℝ))) := by
  have hxBT : sgFactorIntervalX0 ≤ x := (le_max_left _ _).trans hx
  have hxW : sgWidthX0 M ≤ x := (le_max_right _ _).trans hx
  have hfinite := sgFactorIntervalCount_le_width_factor_mul_sum_inv
    x M hM hMα hαβ hβ hxBT hxW
  have hy0two : 2 ≤ brunTitchmarshY0 := by
    unfold brunTitchmarshY0
    norm_num
  have hfourx0 : 4 ≤ sgFactorIntervalX0 := by
    have hpow : 2 ^ 2 ≤ brunTitchmarshY0 ^ 2 := Nat.pow_le_pow_left hy0two 2
    dsimp [sgFactorIntervalX0]
    omega
  have hxnat1 : 1 < x := by omega
  have hx1real : (1 : ℝ) < x := by exact_mod_cast hxnat1
  have hxlogpos : 0 < Real.log (x : ℝ) := Real.log_pos hx1real
  have hxpos : 0 < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hlower : 2 ≤ (x : ℝ) ^ α := two_le_rpow_width_alpha hM hMα hxW
  have hmertens := sum_inv_sgPrimePowerInterval_le_width_mertens x hx1real hαβ hlower
  have hcomppos : 0 < 1 - β := by linarith
  have hconstpos : 0 < 52 / (1 - β) := div_pos (by norm_num) hcomppos
  have hfactorpos : 0 < ((52 / (1 - β)) * (x : ℝ)) / Real.log (x : ℝ) :=
    div_pos (mul_pos hconstpos hxpos) hxlogpos
  have hmul := mul_le_mul_of_nonneg_left hmertens hfactorpos.le
  calc
    (sgFactorIntervalCount x α β : ℝ) ≤
        (((52 / (1 - β)) * (x : ℝ)) / Real.log (x : ℝ)) *
          ∑ ℓ ∈ sgPrimePowerInterval x α β, (1 : ℝ) / ℓ := hfinite
    _ ≤ (((52 / (1 - β)) * (x : ℝ)) / Real.log (x : ℝ)) *
          (8 * Real.log (β / α) + 8 / (α * Real.log (x : ℝ))) := hmul
    _ = ((416 / (1 - β)) * ((x : ℝ) / Real.log (x : ℝ))) *
          (Real.log (β / α) + 1 / (α * Real.log (x : ℝ))) := by
        ring



/-- A completely explicit integer width witness for a positive logarithmic
endpoint `α`.  The additive margin avoids any rounding boundary issues. -/
noncomputable def sgAlphaWidthWitness (α : ℝ) : ℕ := ⌈(1 : ℝ) / α⌉₊ + 20

theorem sgAlphaWidthWitness_ge_nineteen (α : ℝ) :
    19 ≤ sgAlphaWidthWitness α := by
  unfold sgAlphaWidthWitness
  omega

/-- The explicit ceiling witness satisfies the required width inequality. -/
theorem one_div_sgAlphaWidthWitness_lt {α : ℝ} (hα : 0 < α) :
    (1 : ℝ) / (sgAlphaWidthWitness α : ℝ) < α := by
  unfold sgAlphaWidthWitness
  have hinvpos : 0 < (1 : ℝ) / α := div_pos zero_lt_one hα
  have hceil : (1 : ℝ) / α ≤ (⌈(1 : ℝ) / α⌉₊ : ℝ) :=
    Nat.le_ceil ((1 : ℝ) / α)
  have hltbase : (1 : ℝ) / α < (((⌈(1 : ℝ) / α⌉₊ + 20 : ℕ) : ℝ)) := by
    have hcast : (((⌈(1 : ℝ) / α⌉₊ + 20 : ℕ) : ℝ)) =
        (⌈(1 : ℝ) / α⌉₊ : ℝ) + 20 := by
      norm_num
    rw [hcast]
    linarith
  have hrec := one_div_lt_one_div_of_lt hinvpos hltbase
  have hinvinv : (1 : ℝ) / ((1 : ℝ) / α) = α := one_div_one_div α
  rwa [hinvinv] at hrec

/-- An explicit cutoff for fixed `α`, before the finite-width theorem is
repackaged existentially.  This is intentionally very large: it uses the
uniform width-adapted cutoff already needed for the explicit Mertens input. -/
noncomputable def sgFactorIntervalCutoff (α : ℝ) : ℕ :=
  max sgFactorIntervalX0 (sgWidthX0 (sgAlphaWidthWitness α))

/-- The full-population interval bound at a completely explicit cutoff.  For
fixed `α`, this cutoff is `max (2^512) (sgWidthX0 (⌈1/α⌉₊+20))`. -/
theorem sgFactorIntervalCount_le
    (x : ℕ) {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β ≤ 1 / 2)
    (hx : sgFactorIntervalCutoff α ≤ x) :
    (sgFactorIntervalCount x α β : ℝ) ≤
      ((416 / (1 - β)) * ((x : ℝ) / Real.log (x : ℝ))) *
        (Real.log (β / α) + 1 / (α * Real.log (x : ℝ))) := by
  dsimp [sgFactorIntervalCutoff] at hx
  exact sgFactorIntervalCount_le_width_witness x (sgAlphaWidthWitness α) hα
    (sgAlphaWidthWitness_ge_nineteen α) (one_div_sgAlphaWidthWitness_lt hα)
    hαβ hβ hx

/-- A large integer witness placing `1/M` below a positive logarithmic
endpoint `α`. -/
theorem exists_width_witness {α : ℝ} (hα : 0 < α) :
    ∃ M : ℕ, 19 ≤ M ∧ (1 : ℝ) / M < α := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hα
  refine ⟨n + 20, by omega, ?_⟩
  have hn1pos : (0 : ℝ) < (((n + 1 : ℕ) : ℝ)) := by
    exact_mod_cast Nat.succ_pos n
  have hle : (((n + 1 : ℕ) : ℝ)) ≤ (((n + 20 : ℕ) : ℝ)) := by
    exact_mod_cast (by omega : n + 1 ≤ n + 20)
  have hrec := one_div_le_one_div_of_le hn1pos hle
  have hn' : (1 : ℝ) / (((n + 1 : ℕ) : ℝ)) < α := by
    simpa using hn
  exact hrec.trans_lt hn'

/-- Eventual form of the full-population interval bound for fixed width
parameters.  The existential cutoff is explicit once the integer witness `M`
satisfying `1/M < α` is chosen: it is the maximum of `sgFactorIntervalX0` and
`sgWidthX0 M`. -/
theorem sgFactorIntervalCount_le_eventually
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β ≤ 1 / 2) :
    ∃ x₀ : ℕ, ∀ x ≥ x₀,
      (sgFactorIntervalCount x α β : ℝ) ≤
        ((416 / (1 - β)) * ((x : ℝ) / Real.log (x : ℝ))) *
          (Real.log (β / α) + 1 / (α * Real.log (x : ℝ))) := by
  obtain ⟨M, hM, hMα⟩ := exists_width_witness hα
  refine ⟨max sgFactorIntervalX0 (sgWidthX0 M), fun x hx => ?_⟩
  exact sgFactorIntervalCount_le_width_witness x M hα hM hMα hαβ hβ hx

/-- The full population is on the `x/log x` scale for fixed interval widths.
This is the correct order-compatible upper scale; the smaller
`x/(log x)^2` scale is special to inputs also surviving the small-prime sieve. -/
theorem sgFactorIntervalCount_isBigO
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β ≤ 1 / 2) :
    (fun x : ℕ => (sgFactorIntervalCount x α β : ℝ)) =O[atTop]
      fun x : ℕ => (x : ℝ) / Real.log x := by
  obtain ⟨M, hM, hMα⟩ := exists_width_witness hα
  let x₀ : ℕ := max sgFactorIntervalX0 (sgWidthX0 M)
  let C : ℝ := (416 / (1 - β)) * (Real.log (β / α) + 1 / α)
  have hcomppos : 0 < 1 - β := by linarith
  have hratio_gt_one : 1 < β / α := by
    rw [one_lt_div hα]
    exact hαβ
  have hlogratio_pos : 0 < Real.log (β / α) := Real.log_pos hratio_gt_one
  have hCpos : 0 < C := by
    dsimp [C]
    positivity
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_ge_atTop x₀] with x hx
  have hxW : sgWidthX0 M ≤ x := (le_max_right _ _).trans hx
  have hbound := sgFactorIntervalCount_le_width_witness x M hα hM hMα hαβ hβ hx
  have hy0two : 2 ≤ brunTitchmarshY0 := by
    unfold brunTitchmarshY0
    norm_num
  have hfourx0 : 4 ≤ sgFactorIntervalX0 := by
    have hpow : 2 ^ 2 ≤ brunTitchmarshY0 ^ 2 := Nat.pow_le_pow_left hy0two 2
    dsimp [sgFactorIntervalX0]
    omega
  have hxnat1 : 1 < x := by omega
  have hxpos : 0 < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hxlogpos : 0 < Real.log (x : ℝ) :=
    Real.log_pos (by exact_mod_cast hxnat1)
  have hlogge1 : 1 ≤ Real.log (x : ℝ) := one_le_log_x_of_width_threshold hM hxW
  have hαL : α ≤ α * Real.log (x : ℝ) := by
    nth_rewrite 1 [← mul_one α]
    exact mul_le_mul_of_nonneg_left hlogge1 hα.le
  have hsmall : 1 / (α * Real.log (x : ℝ)) ≤ 1 / α :=
    div_le_div_of_nonneg_left zero_le_one hα hαL
  have hwidthle : Real.log (β / α) + 1 / (α * Real.log (x : ℝ)) ≤
      Real.log (β / α) + 1 / α := by linarith
  let A : ℝ := (x : ℝ) / Real.log (x : ℝ)
  have hApos : 0 < A := by
    dsimp [A]
    exact div_pos hxpos hxlogpos
  have hcoeffnonneg : 0 ≤ (416 / (1 - β)) * A := by positivity
  have hmul := mul_le_mul_of_nonneg_left hwidthle hcoeffnonneg
  have hmain : (sgFactorIntervalCount x α β : ℝ) ≤ C * A := by
    calc
      (sgFactorIntervalCount x α β : ℝ) ≤
          ((416 / (1 - β)) * A) *
            (Real.log (β / α) + 1 / (α * Real.log (x : ℝ))) := by
        dsimp [A]
        exact hbound
      _ ≤ ((416 / (1 - β)) * A) * (Real.log (β / α) + 1 / α) := hmul
      _ = C * A := by
        dsimp [C]
        ring
  rw [Real.norm_of_nonneg (show 0 ≤ (sgFactorIntervalCount x α β : ℝ) by positivity),
    Real.norm_of_nonneg (show 0 ≤ (x : ℝ) / Real.log (x : ℝ) by positivity)]
  dsimp [A] at hmain
  exact hmain

end PsiQ2





