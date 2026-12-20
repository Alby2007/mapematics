import PsiQ2.SophieGermain.DenominatorBound
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-! 
# The weighted odd hyperbola identity

This file gives the exact finite rectangle decomposition underlying the
hyperbola estimate for the odd divisor sum.  No analytic estimates are used
here: the main identity is purely combinatorial.
-/

noncomputable section

open Nat hiding log
open Finset Real
open scoped Nat.Prime

namespace PsiQ2

/-- Ordered positive odd factor pairs lying below the hyperbola. -/
def oddHyperbolaPairs (R : ℕ) : Finset (ℕ × ℕ) :=
  ((sgOddUpto R) ×ˢ (sgOddUpto R)).filter fun p => p.1 * p.2 ≤ R

theorem mem_oddHyperbolaPairs {R : ℕ} {p : ℕ × ℕ} :
    p ∈ oddHyperbolaPairs R ↔
      p.1 ∈ sgOddUpto R ∧ p.2 ∈ sgOddUpto R ∧ p.1 * p.2 ≤ R := by
  unfold oddHyperbolaPairs
  constructor
  · intro hp
    have hpf := Finset.mem_filter.mp hp
    have hxy := Finset.mem_product.mp hpf.1
    exact ⟨hxy.1, hxy.2, hpf.2⟩
  · rintro ⟨h1, h2, hprod⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, hprod⟩

theorem oddHyperbolaPairs_eq_biUnion_divisorsAntidiagonal (R : ℕ) :
    oddHyperbolaPairs R =
      (sgOddUpto R).biUnion (fun n => n.divisorsAntidiagonal) := by
  classical
  ext p
  constructor
  · intro hp
    have hp' := mem_oddHyperbolaPairs.mp hp
    rcases hp' with ⟨ha, hb, hprod⟩
    have hadata := Finset.mem_filter.mp ha
    have hbdata := Finset.mem_filter.mp hb
    have haI := Finset.mem_Icc.mp hadata.1
    have hbI := Finset.mem_Icc.mp hbdata.1
    have hapos : 0 < p.1 := haI.1
    have hbpos : 0 < p.2 := hbI.1
    have haodd : Odd p.1 := hadata.2
    have hbodd : Odd p.2 := hbdata.2
    have hprodpos : 0 < p.1 * p.2 := Nat.mul_pos hapos hbpos
    have hprododd : Odd (p.1 * p.2) := haodd.mul hbodd
    have hnmem : p.1 * p.2 ∈ sgOddUpto R :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprodpos, hprod⟩, hprododd⟩
    refine Finset.mem_biUnion.mpr ⟨p.1 * p.2, hnmem, ?_⟩
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, ne_of_gt hprodpos⟩
  · intro hp
    rcases Finset.mem_biUnion.mp hp with ⟨n, hn, hpanti⟩
    have hpdata := Nat.mem_divisorsAntidiagonal.mp hpanti
    have hprod : p.1 * p.2 = n := hpdata.1
    have hndata := Finset.mem_filter.mp hn
    have hnI := Finset.mem_Icc.mp hndata.1
    have hnodd : Odd n := hndata.2
    have hnpos : 0 < n := hnI.1
    have hnR : n ≤ R := hnI.2
    have hp1pos : 0 < p.1 := by
      have hne : p.1 ≠ 0 := by
        intro hz
        rw [hz, zero_mul] at hprod
        omega
      exact Nat.pos_of_ne_zero hne
    have hp2pos : 0 < p.2 := by
      have hne : p.2 ≠ 0 := by
        intro hz
        rw [hz, mul_zero] at hprod
        omega
      exact Nat.pos_of_ne_zero hne
    have hp1dvd : p.1 ∣ n := ⟨p.2, hprod.symm⟩
    have hp2dvd : p.2 ∣ n := ⟨p.1, by rw [mul_comm]; exact hprod.symm⟩
    have hp1le : p.1 ≤ n := Nat.le_of_dvd hnpos hp1dvd
    have hp2le : p.2 ≤ n := Nat.le_of_dvd hnpos hp2dvd
    have hprododd : Odd (p.1 * p.2) := by rw [hprod]; exact hnodd
    have hpodd := Nat.odd_mul.mp hprododd
    have hp1mem : p.1 ∈ sgOddUpto R :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp1pos, hp1le.trans hnR⟩, hpodd.1⟩
    have hp2mem : p.2 ∈ sgOddUpto R :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp2pos, hp2le.trans hnR⟩, hpodd.2⟩
    exact mem_oddHyperbolaPairs.mpr ⟨hp1mem, hp2mem, by rw [hprod]; exact hnR⟩


/-- The part of the odd hyperbola with small first coordinate. -/
def oddHyperbolaLeft (R : ℕ) : Finset (ℕ × ℕ) :=
  (oddHyperbolaPairs R).filter fun p => p.1 ≤ Nat.sqrt R

/-- The part of the odd hyperbola with small second coordinate. -/
def oddHyperbolaRight (R : ℕ) : Finset (ℕ × ℕ) :=
  (oddHyperbolaPairs R).filter fun p => p.2 ≤ Nat.sqrt R

theorem oddHyperbolaPairs_eq_left_union_right (R : ℕ) :
    oddHyperbolaPairs R = oddHyperbolaLeft R ∪ oddHyperbolaRight R := by
  classical
  ext p
  constructor
  · intro hp
    by_cases h1 : p.1 ≤ Nat.sqrt R
    · exact Finset.mem_union.mpr <| Or.inl <|
        Finset.mem_filter.mpr ⟨hp, h1⟩
    · by_cases h2 : p.2 ≤ Nat.sqrt R
      · exact Finset.mem_union.mpr <| Or.inr <|
          Finset.mem_filter.mpr ⟨hp, h2⟩
      · exfalso
        have hpdata := mem_oddHyperbolaPairs.mp hp
        have hs1 : Nat.sqrt R < p.1 := Nat.lt_of_not_ge h1
        have hs2 : Nat.sqrt R < p.2 := Nat.lt_of_not_ge h2
        have hsucc1 : Nat.sqrt R + 1 ≤ p.1 := Nat.succ_le_of_lt hs1
        have hsucc2 : Nat.sqrt R + 1 ≤ p.2 := Nat.succ_le_of_lt hs2
        have hpos : 0 < Nat.sqrt R + 1 := by omega
        have hsquare : (Nat.sqrt R + 1) * (Nat.sqrt R + 1) ≤ p.1 * p.2 :=
          Nat.mul_le_mul hsucc1 hsucc2
        have hlt : R < (Nat.sqrt R + 1) * (Nat.sqrt R + 1) := by
          simpa [Nat.succ_eq_add_one, pow_two] using Nat.lt_succ_sqrt' R
        exact not_le_of_gt (hlt.trans_le (hsquare.trans hpdata.2.2)) le_rfl
  · intro hp
    rcases Finset.mem_union.mp hp with hpL | hpR
    · exact (Finset.mem_filter.mp hpL).1
    · exact (Finset.mem_filter.mp hpR).1

theorem oddHyperbolaLeft_inter_right_eq_pairBox (R : ℕ) :
    oddHyperbolaLeft R ∩ oddHyperbolaRight R = sgOddPairBox R := by
  classical
  ext p
  constructor
  · intro hp
    rcases Finset.mem_inter.mp hp with ⟨hpL, hpR⟩
    have hpH := (Finset.mem_filter.mp hpL).1
    have hp1s := (Finset.mem_filter.mp hpL).2
    have hp2s := (Finset.mem_filter.mp hpR).2
    have hpdata := mem_oddHyperbolaPairs.mp hpH
    have hp1data := Finset.mem_filter.mp hpdata.1
    have hp2data := Finset.mem_filter.mp hpdata.2.1
    have hp1sq : p.1 * p.1 ≤ R := Nat.le_sqrt.mp hp1s
    have hp2sq : p.2 * p.2 ≤ R := Nat.le_sqrt.mp hp2s
    unfold sgOddPairBox
    apply Finset.mem_product.mpr
    constructor
    · exact Finset.mem_filter.mpr ⟨hpdata.1, hp1sq⟩
    · exact Finset.mem_filter.mpr ⟨hpdata.2.1, hp2sq⟩
  · intro hp
    unfold sgOddPairBox at hp
    have hxy := Finset.mem_product.mp hp
    have hxdata := Finset.mem_filter.mp hxy.1
    have hydata := Finset.mem_filter.mp hxy.2
    have hp1H : p.1 ∈ sgOddUpto R := hxdata.1
    have hp2H : p.2 ∈ sgOddUpto R := hydata.1
    have hp1sq : p.1 * p.1 ≤ R := hxdata.2
    have hp2sq : p.2 * p.2 ≤ R := hydata.2
    have hp1s : p.1 ≤ Nat.sqrt R := Nat.le_sqrt.mpr hp1sq
    have hp2s : p.2 ≤ Nat.sqrt R := Nat.le_sqrt.mpr hp2sq
    have hp1pos : 0 < p.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1H).1).1
    have hp2pos : 0 < p.2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2H).1).1
    have hprodle : p.1 * p.2 ≤ R := by
      rcases le_or_gt p.1 p.2 with hle | hgt
      · exact (Nat.mul_le_mul_right p.2 hle).trans hp2sq
      · exact (Nat.mul_le_mul_left p.1 (Nat.le_of_lt hgt)).trans hp1sq
    have hpH : p ∈ oddHyperbolaPairs R :=
      mem_oddHyperbolaPairs.mpr ⟨hp1H, hp2H, hprodle⟩
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨hpH, hp1s⟩, Finset.mem_filter.mpr ⟨hpH, hp2s⟩⟩


theorem filter_oddUpto_mul_le_eq_oddUpto_div {a R : ℕ} (ha : 0 < a) :
    (sgOddUpto R).filter (fun b => a * b ≤ R) = sgOddUpto (R / a) := by
  classical
  ext b
  constructor
  · intro hb
    have hb' := Finset.mem_filter.mp hb
    have hboddmem := Finset.mem_filter.mp hb'.1
    have hbI := Finset.mem_Icc.mp hboddmem.1
    have hbodd : Odd b := hboddmem.2
    have hdiv : b ≤ R / a := by
      have hba : b * a ≤ R := by
        rw [mul_comm]
        exact hb'.2
      exact (Nat.le_div_iff_mul_le ha).mpr hba
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hbI.1, hdiv⟩, hbodd⟩
  · intro hb
    have hboddmem := Finset.mem_filter.mp hb
    have hbI := Finset.mem_Icc.mp hboddmem.1
    have hbodd : Odd b := hboddmem.2
    have hleRdiv : b ≤ R / a := hbI.2
    have hmulba : b * a ≤ R := (Nat.le_div_iff_mul_le ha).mp hleRdiv
    have hmulab : a * b ≤ R := by rwa [mul_comm] at hmulba
    have hleR : b ≤ R := hleRdiv.trans (Nat.div_le_self R a)
    refine Finset.mem_filter.mpr ⟨?_, hmulab⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hbI.1, hleR⟩, hbodd⟩

/-- The one-sided hyperbola rectangle sum. -/
noncomputable def oddHyperbolaRectangleSum (R : ℕ) : ℝ :=
  ∑ a ∈ sgOddSquareSide R, (1 : ℝ) / a *
    ∑ b ∈ sgOddUpto (R / a), (1 : ℝ) / b

theorem oddHyperbolaLeft_eq_product_filter (R : ℕ) :
    oddHyperbolaLeft R =
      ((sgOddSquareSide R) ×ˢ (sgOddUpto R)).filter fun p => p.1 * p.2 ≤ R := by
  classical
  ext p
  constructor
  · intro hp
    have hp' := Finset.mem_filter.mp hp
    have hpH := hp'.1
    have hp1s := hp'.2
    have hpdata := mem_oddHyperbolaPairs.mp hpH
    have hp1sq : p.1 * p.1 ≤ R := Nat.le_sqrt.mp hp1s
    have hp1square : p.1 ∈ sgOddSquareSide R :=
      Finset.mem_filter.mpr ⟨hpdata.1, hp1sq⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hp1square, hpdata.2.1⟩, hpdata.2.2⟩
  · intro hp
    have hp' := Finset.mem_filter.mp hp
    have hxy := Finset.mem_product.mp hp'.1
    have hxdata := Finset.mem_filter.mp hxy.1
    have hp1H : p.1 ∈ sgOddUpto R := hxdata.1
    have hp2H : p.2 ∈ sgOddUpto R := hxy.2
    have hp1sq : p.1 * p.1 ≤ R := hxdata.2
    have hp1s : p.1 ≤ Nat.sqrt R := Nat.le_sqrt.mpr hp1sq
    have hpH : p ∈ oddHyperbolaPairs R :=
      mem_oddHyperbolaPairs.mpr ⟨hp1H, hp2H, hp'.2⟩
    exact Finset.mem_filter.mpr ⟨hpH, hp1s⟩

theorem sum_oddHyperbolaLeft_eq_rectangleSum (R : ℕ) :
    (∑ p ∈ oddHyperbolaLeft R, (1 : ℝ) / (p.1 * p.2)) =
      oddHyperbolaRectangleSum R := by
  classical
  rw [oddHyperbolaLeft_eq_product_filter]
  unfold oddHyperbolaRectangleSum
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hadata := Finset.mem_filter.mp ha
  have haH : a ∈ sgOddUpto R := hadata.1
  have hapos : 0 < a := (Finset.mem_Icc.mp (Finset.mem_filter.mp haH).1).1
  rw [← filter_oddUpto_mul_le_eq_oddUpto_div (a := a) (R := R) hapos]
  rw [Finset.sum_filter]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  by_cases hab : a * b ≤ R
  · simp [hab]
    rw [mul_comm]
  · simp [hab]


theorem oddHyperbolaRight_eq_product_filter (R : ℕ) :
    oddHyperbolaRight R =
      ((sgOddUpto R) ×ˢ (sgOddSquareSide R)).filter fun p => p.1 * p.2 ≤ R := by
  classical
  ext p
  constructor
  · intro hp
    have hp' := Finset.mem_filter.mp hp
    have hpH := hp'.1
    have hp2s := hp'.2
    have hpdata := mem_oddHyperbolaPairs.mp hpH
    have hp2sq : p.2 * p.2 ≤ R := Nat.le_sqrt.mp hp2s
    have hp2square : p.2 ∈ sgOddSquareSide R :=
      Finset.mem_filter.mpr ⟨hpdata.2.1, hp2sq⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hpdata.1, hp2square⟩, hpdata.2.2⟩
  · intro hp
    have hp' := Finset.mem_filter.mp hp
    have hxy := Finset.mem_product.mp hp'.1
    have hydata := Finset.mem_filter.mp hxy.2
    have hp1H : p.1 ∈ sgOddUpto R := hxy.1
    have hp2H : p.2 ∈ sgOddUpto R := hydata.1
    have hp2sq : p.2 * p.2 ≤ R := hydata.2
    have hp2s : p.2 ≤ Nat.sqrt R := Nat.le_sqrt.mpr hp2sq
    have hpH : p ∈ oddHyperbolaPairs R :=
      mem_oddHyperbolaPairs.mpr ⟨hp1H, hp2H, hp'.2⟩
    exact Finset.mem_filter.mpr ⟨hpH, hp2s⟩

theorem sum_oddHyperbolaRight_eq_rectangleSum (R : ℕ) :
    (∑ p ∈ oddHyperbolaRight R, (1 : ℝ) / (p.1 * p.2)) =
      oddHyperbolaRectangleSum R := by
  classical
  rw [oddHyperbolaRight_eq_product_filter]
  unfold oddHyperbolaRectangleSum
  rw [Finset.sum_filter, Finset.sum_product]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hbdata := Finset.mem_filter.mp hb
  have hbH : b ∈ sgOddUpto R := hbdata.1
  have hbpos : 0 < b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hbH).1).1
  rw [← filter_oddUpto_mul_le_eq_oddUpto_div (a := b) (R := R) hbpos]
  rw [Finset.sum_filter]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  by_cases hab : b * a ≤ R
  · have hab' : a * b ≤ R := by rwa [mul_comm] at hab
    simp [hab, hab']
  · have hab' : ¬ a * b ≤ R := by
      intro hle
      exact hab (by rwa [mul_comm] at hle)
    simp [hab, hab']


/-- The finite hyperbola identity in weighted form. -/
theorem sum_oddHyperbolaPairs_eq_two_mul_rectangle_sub_sq (R : ℕ) :
    (∑ p ∈ oddHyperbolaPairs R, (1 : ℝ) / (p.1 * p.2)) =
      2 * oddHyperbolaRectangleSum R -
        (∑ a ∈ sgOddSquareSide R, (1 : ℝ) / a) ^ 2 := by
  classical
  let w : ℕ × ℕ → ℝ := fun p => (1 : ℝ) / (p.1 * p.2)
  have hui := Finset.sum_union_inter (s₁ := oddHyperbolaLeft R)
    (s₂ := oddHyperbolaRight R) (f := w)
  rw [← oddHyperbolaPairs_eq_left_union_right R] at hui
  have hinter : (∑ x ∈ oddHyperbolaLeft R ∩ oddHyperbolaRight R, w x) =
      (∑ a ∈ sgOddSquareSide R, (1 : ℝ) / a) ^ 2 := by
    rw [oddHyperbolaLeft_inter_right_eq_pairBox]
    exact sum_oddPairBox_eq_sq R
  have hL : (∑ x ∈ oddHyperbolaLeft R, w x) = oddHyperbolaRectangleSum R :=
    sum_oddHyperbolaLeft_eq_rectangleSum R
  have hR : (∑ x ∈ oddHyperbolaRight R, w x) = oddHyperbolaRectangleSum R :=
    sum_oddHyperbolaRight_eq_rectangleSum R
  rw [hinter, hL, hR] at hui
  change (∑ x ∈ oddHyperbolaPairs R, w x) =
    2 * oddHyperbolaRectangleSum R -
      (∑ a ∈ sgOddSquareSide R, (1 : ℝ) / a) ^ 2
  linarith

/-- The exact weighted hyperbola unpacking of the odd divisor sum. -/
theorem sum_oddHyperbolaPairs_eq_sum_odd_tau_div (R : ℕ) :
    (∑ p ∈ oddHyperbolaPairs R, (1 : ℝ) / (p.1 * p.2)) =
      ∑ n ∈ sgOddUpto R, (n.divisors.card : ℝ) / n := by
  classical
  have hpair : (↑(sgOddUpto R) : Set ℕ).PairwiseDisjoint fun n => n.divisorsAntidiagonal := by
    intro m hm n hn hne
    exact disjoint_divisorsAntidiagonal_of_ne hne
  rw [oddHyperbolaPairs_eq_biUnion_divisorsAntidiagonal]
  calc
    (∑ x ∈ (sgOddUpto R).biUnion (fun n => n.divisorsAntidiagonal),
        (1 : ℝ) / (x.1 * x.2)) =
        ∑ n ∈ sgOddUpto R,
          ∑ x ∈ n.divisorsAntidiagonal, (1 : ℝ) / (x.1 * x.2) :=
      Finset.sum_biUnion hpair
    _ = ∑ n ∈ sgOddUpto R, (n.divisors.card : ℝ) / n := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hnpos : 0 < n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
        exact sum_divisorsAntidiagonal_inv_mul_eq_card_div (ne_of_gt hnpos)

/-- The square-root side condition is exactly the natural square-root cutoff. -/
theorem sgOddSquareSide_eq_oddUpto_sqrt (R : ℕ) :
    sgOddSquareSide R = sgOddUpto (Nat.sqrt R) := by
  classical
  ext a
  constructor
  · intro ha
    have hdata := Finset.mem_filter.mp ha
    have haR := Finset.mem_filter.mp hdata.1
    have haI := Finset.mem_Icc.mp haR.1
    have haodd : Odd a := haR.2
    have hasqrt : a ≤ Nat.sqrt R := Nat.le_sqrt.mpr hdata.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨haI.1, hasqrt⟩, haodd⟩
  · intro ha
    have hdata := Finset.mem_filter.mp ha
    have haI := Finset.mem_Icc.mp hdata.1
    have haodd : Odd a := hdata.2
    have hasq : a * a ≤ R := Nat.le_sqrt.mp haI.2
    have haR : a ≤ R := haI.2.trans (Nat.sqrt_le_self R)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨haI.1, haR⟩, haodd⟩, hasq⟩

lemma integral_log_div_self {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in a..b, Real.log x / x = ((Real.log b) ^ 2 - (Real.log a) ^ 2) / 2 := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => (Real.log x) ^ 2 / 2) (Real.log x / x) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hxpos : 0 < x := ha.trans_le hx.1
    have hd := ((hasDerivAt_log hxpos.ne').pow 2).div_const 2
    convert hd using 1
    field_simp [hxpos.ne']
    ring
  have hcont : ContinuousOn (fun x : ℝ => Real.log x / x) (Set.uIcc a b) := by
    apply ContinuousOn.div
    · exact continuousOn_log.mono fun x hx => by
        rw [Set.uIcc_of_le hab] at hx
        exact ne_of_gt (ha.trans_le hx.1)
    · exact continuousOn_id
    · intro x hx
      rw [Set.uIcc_of_le hab] at hx
      exact ne_of_gt (ha.trans_le hx.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  ring

lemma sum_Ico_three_log_div_succ_le {N : ℕ} (hN : 4 ≤ N) :
    (∑ i ∈ Finset.Ico 3 N, Real.log ((i + 1 : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ)) ≤
      (Real.log N) ^ 2 / 2 := by
  have hab : (3 : ℕ) ≤ N := by omega
  have hanti0 := Real.log_div_self_antitoneOn
  have hanti : AntitoneOn (fun x : ℝ => Real.log x / x) (Set.Icc (3 : ℝ) N) := by
    intro x hx y hy hxy
    apply hanti0
    · exact Real.exp_one_lt_three.le.trans hx.1
    · exact Real.exp_one_lt_three.le.trans hy.1
    · exact hxy
  have hsum := hanti.sum_le_integral_Ico (a := 3) (b := N) hab
  have hint := integral_log_div_self (a := (3 : ℝ)) (b := (N : ℝ))
    (by norm_num) (by exact_mod_cast hab)
  have hlogsqnonneg : 0 ≤ (Real.log (3 : ℝ)) ^ 2 := by positivity
  calc
    (∑ i ∈ Finset.Ico 3 N, Real.log ((i + 1 : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ)) ≤
        ∫ x in (3 : ℝ)..(N : ℝ), Real.log x / x := hsum
    _ = ((Real.log N) ^ 2 - (Real.log 3) ^ 2) / 2 := hint
    _ ≤ (Real.log N) ^ 2 / 2 := by linarith

theorem log_div_nat_succ_le_one (j : ℕ) :
    Real.log ((j + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) ≤ 1 := by
  have hnpos : 0 < ((j + 1 : ℕ) : ℝ) := by positivity
  have hlog := Real.log_le_self (show 0 ≤ ((j + 1 : ℕ) : ℝ) by positivity)
  exact (div_le_iff₀ hnpos).mpr (by simpa using hlog)

/-- A polynomial-logarithmic finite sum bound, with deliberately generous
lower-order constants. -/
theorem sum_range_log_div_succ_le_half_log_sq_add_six (N : ℕ) :
    (∑ j ∈ Finset.range N,
      Real.log ((j + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) ≤
      (Real.log N) ^ 2 / 2 + 6 := by
  by_cases hN4 : 4 ≤ N
  · have hunion : Finset.range N = Finset.Ico 0 3 ∪ Finset.Ico 3 N := by
      rw [Finset.range_eq_Ico]
      exact (Finset.Ico_union_Ico_eq_Ico (by omega : 0 ≤ 3) (by omega : 3 ≤ N)).symm
    rw [hunion, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 0 3 N)]
    have hfirst :
        (∑ j ∈ Finset.Ico 0 3,
          Real.log ((j + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) ≤ 3 := by
      calc
        (∑ j ∈ Finset.Ico 0 3,
          Real.log ((j + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) ≤
            ∑ j ∈ Finset.Ico 0 3, (1 : ℝ) :=
          Finset.sum_le_sum fun j hj => log_div_nat_succ_le_one j
        _ = 3 := by norm_num
    have htail := sum_Ico_three_log_div_succ_le hN4
    linarith
  · have hsmall : ∑ j ∈ Finset.range N,
        Real.log ((j + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) ≤ 3 := by
      calc
        ∑ j ∈ Finset.range N,
          Real.log ((j + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) ≤
            ∑ j ∈ Finset.range N, (1 : ℝ) :=
          Finset.sum_le_sum fun j hj => log_div_nat_succ_le_one j
        _ = N := by simp
        _ ≤ 3 := by
          have hN3 : N ≤ 3 := by omega
          exact_mod_cast hN3
    have hsqnonneg : 0 ≤ (Real.log N) ^ 2 / 2 := by positivity
    linarith

theorem sum_range_inv_sq_succ_le_two (m : ℕ) :
    (∑ j ∈ Finset.range m, (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹) ≤ 2 := by
  have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (m + 1)
  have hshift := Finset.sum_Ico_add (fun i : ℕ => ((i : ℝ) ^ 2)⁻¹) 0 m 1
  have hico : Finset.Ico 1 (m + 1) = Finset.Ioo 0 (m + 1) := by
    ext x
    simp [Nat.succ_le_iff]
  rw [Finset.range_eq_Ico]
  calc
    (∑ x ∈ Finset.Ico 0 m, (((x + 1 : ℕ) : ℝ) ^ 2)⁻¹) =
        ∑ x ∈ Finset.Ico 1 (m + 1), ((x : ℝ) ^ 2)⁻¹ := by
      simpa [add_comm] using hshift
    _ = ∑ x ∈ Finset.Ioo 0 (m + 1), ((x : ℝ) ^ 2)⁻¹ := by rw [hico]
    _ ≤ 2 := by simpa using h

theorem inv_odd_le_half_inv_succ_add_half_inv_sq (j : ℕ) :
    (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ≤
      (1 / 2 : ℝ) * (1 / ((j + 1 : ℕ) : ℝ)) +
        (1 / 2 : ℝ) * ((((j + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
  set t : ℝ := ((j + 1 : ℕ) : ℝ)
  have htcast : ((j + 1 : ℕ) : ℝ) = t := rfl
  have htge : (1 : ℝ) ≤ t := by
    dsimp [t]
    exact_mod_cast (by omega : 1 ≤ j + 1)
  have htpos : 0 < t := by positivity
  have hoddcast : ((2 * j + 1 : ℕ) : ℝ) = 2 * t - 1 := by
    dsimp [t]
    push_cast
    ring
  have hdenpos : 0 < 2 * t - 1 := by linarith
  rw [hoddcast, ← htcast]
  have hdiff : 0 ≤ (t + 1) / (2 * t ^ 2) - 1 / (2 * t - 1) := by
    have hnum : 0 ≤ t - 1 := by linarith
    have hden : 0 < 2 * t ^ 2 * (2 * t - 1) := by positivity
    have heq : (t + 1) / (2 * t ^ 2) - 1 / (2 * t - 1) =
        (t - 1) / (2 * t ^ 2 * (2 * t - 1)) := by
      rw [div_sub_div _ _ (by positivity : 2 * t ^ 2 ≠ 0) (ne_of_gt hdenpos)]
      congr 1
      ring
    rw [heq]
    exact div_nonneg hnum hden.le
  have hcombine : (1 / 2 : ℝ) * (1 / t) + (1 / 2 : ℝ) * (t ^ 2)⁻¹ =
      (t + 1) / (2 * t ^ 2) := by
    field_simp [ne_of_gt htpos]
  rw [hcombine]
  exact sub_nonneg.mp hdiff

/-- Upper bound for the reciprocal sum over odd positive integers. -/
theorem sum_inv_odd_le_three_halves_add_half_log {N : ℕ} (hN : 1 ≤ N) :
    (∑ a ∈ sgOddUpto N, (1 : ℝ) / a) ≤
      (3 / 2 : ℝ) + (1 / 2 : ℝ) * Real.log N := by
  classical
  let m : ℕ := (N + 1) / 2
  rw [sgOddUpto_eq_image]
  rw [Finset.sum_image]
  · calc
      (∑ x ∈ Finset.range m, (1 : ℝ) / ((2 * x + 1 : ℕ) : ℝ)) ≤
          ∑ j ∈ Finset.range m,
            ((1 / 2 : ℝ) * (1 / ((j + 1 : ℕ) : ℝ)) +
              (1 / 2 : ℝ) * ((((j + 1 : ℕ) : ℝ) ^ 2)⁻¹)) :=
        Finset.sum_le_sum fun j hj => inv_odd_le_half_inv_succ_add_half_inv_sq j
      _ = (1 / 2 : ℝ) *
            (∑ j ∈ Finset.range m, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) +
          (1 / 2 : ℝ) *
            (∑ j ∈ Finset.range m, (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      _ = (1 / 2 : ℝ) * (harmonic m : ℝ) +
          (1 / 2 : ℝ) *
            (∑ j ∈ Finset.range m, (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
        congr 1
        rw [harmonic_real_eq_sum_range]
        simp only [Nat.cast_add, Nat.cast_one]
      _ ≤ (1 / 2 : ℝ) * (harmonic m : ℝ) + (1 / 2 : ℝ) * 2 := by
        have hsqhalf : (1 / 2 : ℝ) *
            (∑ j ∈ Finset.range m, (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹) ≤
              (1 / 2 : ℝ) * 2 := by
          gcongr
          exact sum_range_inv_sq_succ_le_two m
        linarith
      _ ≤ (1 / 2 : ℝ) * (1 + Real.log m) + (1 / 2 : ℝ) * 2 := by
        have hharhalf : (1 / 2 : ℝ) * (harmonic m : ℝ) ≤
            (1 / 2 : ℝ) * (1 + Real.log m) := by
          gcongr
          exact harmonic_le_one_add_log m
        linarith
      _ ≤ (3 / 2 : ℝ) + (1 / 2 : ℝ) * Real.log N := by
        have hmle : m ≤ N := by
          dsimp [m]
          omega
        have hmpos : 0 < m := by
          dsimp [m]
          omega
        have hmposreal : 0 < (m : ℝ) := by positivity
        have hmreal : (m : ℝ) ≤ N := by exact_mod_cast hmle
        have hlogmn : Real.log m ≤ Real.log N := Real.log_le_log hmposreal hmreal
        nlinarith
  · intro a ha b hb hab
    change 2 * a + 1 = 2 * b + 1 at hab
    omega

/-- The logarithmically weighted reciprocal sum over odd integers. -/
noncomputable def oddLogDivSum (N : ℕ) : ℝ :=
  ∑ a ∈ sgOddUpto N, Real.log a / a

theorem log_div_odd_term_le_half_log_div_succ_add_two_div_succ (j : ℕ) :
    Real.log ((2 * j + 1 : ℕ) : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ≤
      (1 / 2 : ℝ) * Real.log ((j + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) +
        2 / ((j + 1 : ℕ) : ℝ) := by
  set t : ℝ := ((j + 1 : ℕ) : ℝ)
  have htcast : ((j + 1 : ℕ) : ℝ) = t := rfl
  have htge : (1 : ℝ) ≤ t := by
    dsimp [t]
    exact_mod_cast (by omega : 1 ≤ j + 1)
  have htpos : 0 < t := by positivity
  have hoddcast : ((2 * j + 1 : ℕ) : ℝ) = 2 * t - 1 := by
    dsimp [t]
    push_cast
    ring
  have hdenpos : 0 < 2 * t - 1 := by linarith
  set l : ℝ := Real.log t
  have hlnonneg : 0 ≤ l := by
    dsimp [l]
    exact Real.log_nonneg htge
  have hlle : l ≤ t := by
    dsimp [l]
    exact Real.log_le_self (by positivity)
  have hlog2lt : Real.log 2 < 1 := by
    have h2lt : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
    have hlt := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) h2lt
    rwa [Real.log_exp] at hlt
  have hlognum : Real.log (2 * t - 1) ≤ l + Real.log 2 := by
    have hle : 2 * t - 1 ≤ 2 * t := by linarith
    have hmono : Real.log (2 * t - 1) ≤ Real.log (2 * t) :=
      Real.log_le_log hdenpos hle
    have hlogmul : Real.log (2 * t) = Real.log 2 + Real.log t := by
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt htpos)]
    rw [hlogmul] at hmono
    dsimp [l]
    linarith
  have hmainmul : t * Real.log (2 * t - 1) ≤
      (2 * t - 1) * ((1 / 2 : ℝ) * l + 2) := by
    have hupper : t * Real.log (2 * t - 1) ≤ t * (l + Real.log 2) :=
      mul_le_mul_of_nonneg_left hlognum htpos.le
    have halg : t * (l + Real.log 2) ≤
        (2 * t - 1) * ((1 / 2 : ℝ) * l + 2) := by
      nlinarith
    exact hupper.trans halg
  have htargetcast : Real.log ((2 * j + 1 : ℕ) : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ≤
      (((1 / 2 : ℝ) * l + 2) / t) := by
    rw [hoddcast]
    exact (div_le_div_iff₀ hdenpos htpos).mpr (by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hmainmul)
  calc
    Real.log ((2 * j + 1 : ℕ) : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ≤
        (((1 / 2 : ℝ) * l + 2) / t) := htargetcast
    _ = (1 / 2 : ℝ) * Real.log ((j + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) +
        2 / ((j + 1 : ℕ) : ℝ) := by
      dsimp [l]
      rw [← htcast]
      ring

/-- The odd logarithmic reciprocal sum has leading coefficient `1/4`, one half
of the integral coefficient caused by the odd density. -/
theorem oddLogDivSum_le_quarter_log_sq_add_two_log_add_five
    {N : ℕ} (hN : 1 ≤ N) :
    oddLogDivSum N ≤
      (Real.log N) ^ 2 / 4 + 2 * Real.log N + 5 := by
  classical
  let m : ℕ := (N + 1) / 2
  unfold oddLogDivSum
  rw [sgOddUpto_eq_image]
  rw [Finset.sum_image]
  · calc
      (∑ x ∈ Finset.range m,
          Real.log ((2 * x + 1 : ℕ) : ℝ) / ((2 * x + 1 : ℕ) : ℝ)) ≤
          ∑ j ∈ Finset.range m,
            ((1 / 2 : ℝ) * Real.log ((j + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) +
              2 / ((j + 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun j hj =>
          log_div_odd_term_le_half_log_div_succ_add_two_div_succ j
      _ = (1 / 2 : ℝ) *
            (∑ j ∈ Finset.range m,
              Real.log ((j + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) +
          2 * (∑ j ∈ Finset.range m, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        ring
      _ = (1 / 2 : ℝ) *
            (∑ j ∈ Finset.range m,
              Real.log ((j + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) +
          2 * (harmonic m : ℝ) := by
        congr 1
        rw [harmonic_real_eq_sum_range]
        simp only [Nat.cast_add, Nat.cast_one]
      _ ≤ (1 / 2 : ℝ) * (((Real.log m) ^ 2 / 2) + 6) +
          2 * (1 + Real.log m) := by
        have hUhalf : (1 / 2 : ℝ) *
            (∑ j ∈ Finset.range m,
              Real.log ((j + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) ≤
            (1 / 2 : ℝ) * (((Real.log m) ^ 2 / 2) + 6) := by
          gcongr
          exact sum_range_log_div_succ_le_half_log_sq_add_six m
        have hHtwo : 2 * (harmonic m : ℝ) ≤ 2 * (1 + Real.log m) := by
          gcongr
          exact harmonic_le_one_add_log m
        linarith
      _ ≤ (Real.log N) ^ 2 / 4 + 2 * Real.log N + 5 := by
        have hmle : m ≤ N := by
          dsimp [m]
          omega
        have hmpos : 0 < m := by
          dsimp [m]
          omega
        have hmposreal : 0 < (m : ℝ) := by positivity
        have hmreal : (m : ℝ) ≤ N := by exact_mod_cast hmle
        have hlogmn : Real.log m ≤ Real.log N := Real.log_le_log hmposreal hmreal
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
        have hlogmnonneg : 0 ≤ Real.log m := Real.log_nonneg hm1
        have hsqle : (Real.log m) ^ 2 / 4 ≤ (Real.log N) ^ 2 / 4 := by
          have h := pow_le_pow_left₀ hlogmnonneg hlogmn 2
          nlinarith
        nlinarith
  · intro a ha b hb hab
    change 2 * a + 1 = 2 * b + 1 at hab
    omega

/-- Integer division by `a` loses at most a factor of two when the quotient is
positive. -/
lemma real_div_two_mul_le_nat_div {R a : ℕ} (ha : 0 < a) (hn : 0 < R / a) :
    (R : ℝ) / (2 * a) ≤ ((R / a : ℕ) : ℝ) := by
  have hlt0 : R < (R / a).succ * a :=
    (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self (R / a))
  have hlt : R < a * (R / a + 1) := by
    simpa [Nat.succ_eq_add_one, mul_comm, mul_left_comm] using hlt0
  have hsucc : R / a + 1 ≤ 2 * (R / a) := by omega
  have hle : R < 2 * a * (R / a) := by
    calc
      R < a * (R / a + 1) := hlt
      _ ≤ a * (2 * (R / a)) := Nat.mul_le_mul_left a hsucc
      _ = 2 * a * (R / a) := by ring
  have hleR : (R : ℝ) ≤ (2 * a * (R / a) : ℕ) := by
    exact_mod_cast hle.le
  have hapos : (0 : ℝ) < 2 * a := by positivity
  calc
    (R : ℝ) / (2 * a) ≤ ((2 * a * (R / a) : ℕ) : ℝ) / (2 * a) := by
      exact div_le_div_of_nonneg_right hleR hapos.le
    _ = ((R / a : ℕ) : ℝ) := by
      have hcast : ((2 * a * (R / a) : ℕ) : ℝ) =
          (2 * (a : ℝ)) * ((R / a : ℕ) : ℝ) := by
        norm_num
      rw [hcast]
      exact mul_div_cancel_left₀ ((R / a : ℕ) : ℝ) (by positivity : 2 * (a : ℝ) ≠ 0)

/-- The logarithmic cost of replacing real division by integer division is at
most `log 2`, whenever the integer quotient is positive. -/
lemma log_real_div_sub_log_two_le_log_nat_div {R a : ℕ}
    (ha : 0 < a) (hR : 0 < R) (hn : 0 < R / a) :
    Real.log ((R : ℝ) / a) - Real.log 2 ≤ Real.log ((R / a : ℕ) : ℝ) := by
  have hbase := real_div_two_mul_le_nat_div (R := R) (a := a) ha hn
  have hleftpos : 0 < (R : ℝ) / (2 * a) := by positivity
  have hnrealpos : 0 < ((R / a : ℕ) : ℝ) := by positivity
  have hlog := Real.log_le_log hleftpos hbase
  have halgebra : (R : ℝ) / (2 * a) = ((R : ℝ) / a) / 2 := by ring
  rw [halgebra] at hlog
  have hnumpos : (0 : ℝ) < (R : ℝ) / a := by positivity
  have hlogdiv : Real.log (((R : ℝ) / a) / 2) =
      Real.log ((R : ℝ) / a) - Real.log 2 := by
    rw [Real.log_div (ne_of_gt hnumpos) (by norm_num : (2 : ℝ) ≠ 0)]
  rwa [hlogdiv] at hlog

/-- Lower expansion of the one-sided rectangle sum.  The unit correction comes
from integer division and is absorbed into the linear error term. -/
theorem half_log_sub_two_mul_recip_sub_logdiv_le_rectangle
    {R : ℕ} (hR : 256 ≤ R) :
    (1 / 2 : ℝ) *
        ((Real.log R - 2) * (∑ a ∈ sgOddUpto (Nat.sqrt R), (1 : ℝ) / a) -
          oddLogDivSum (Nat.sqrt R)) ≤
      oddHyperbolaRectangleSum R := by
  classical
  let q : ℕ := Nat.sqrt R
  let H : ℝ := ∑ a ∈ sgOddUpto q, (1 : ℝ) / a
  let T : ℝ := oddLogDivSum q
  have hq16 : 16 ≤ q := by
    dsimp [q]
    exact Nat.le_sqrt.mpr (by omega : 16 * 16 ≤ R)
  have hqpos : 0 < q := by omega
  unfold oddHyperbolaRectangleSum
  rw [sgOddSquareSide_eq_oddUpto_sqrt]
  change (1 / 2 : ℝ) * ((Real.log R - 2) * H - T) ≤
    ∑ a ∈ sgOddUpto q,
      (1 : ℝ) / a * (∑ b ∈ sgOddUpto (R / a), (1 : ℝ) / b)
  have hpoint : ∀ a ∈ sgOddUpto q,
      (1 : ℝ) / a * ((1 / 2 : ℝ) * (Real.log ((R : ℝ) / a) - 2)) ≤
        (1 : ℝ) / a * (∑ b ∈ sgOddUpto (R / a), (1 : ℝ) / b) := by
    intro a ha
    have hdata := Finset.mem_filter.mp ha
    have haI := Finset.mem_Icc.mp hdata.1
    have hapos : 0 < a := haI.1
    have haq : a ≤ q := haI.2
    have haposreal : (0 : ℝ) < a := by positivity
    have hRpos : 0 < R := by omega
    have hqa : q * a ≤ R := by
      calc
        q * a ≤ q * q := Nat.mul_le_mul_left q haq
        _ ≤ R := Nat.sqrt_le R
    have hqdiv : q ≤ R / a := (Nat.le_div_iff_mul_le hapos).mpr hqa
    have hn2 : 2 ≤ R / a := by omega
    have hnpos : 0 < R / a := by omega
    have hlog2lt : Real.log 2 < 1 := by
      have h2lt : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
      have hlt := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) h2lt
      rwa [Real.log_exp] at hlt
    have hcorr := log_real_div_sub_log_two_le_log_nat_div
      (R := R) (a := a) hapos hRpos hnpos
    have hinnerlog : (1 / 2 : ℝ) * (Real.log ((R : ℝ) / a) - 2) ≤
        (1 / 2 : ℝ) * Real.log (((R / a : ℕ) : ℝ) / 2) := by
      have hstep : Real.log ((R : ℝ) / a) - 2 ≤
          Real.log (((R / a : ℕ) : ℝ) / 2) := by
        have hnrealpos : 0 < ((R / a : ℕ) : ℝ) := by positivity
        have hloghalf : Real.log (((R / a : ℕ) : ℝ) / 2) =
            Real.log ((R / a : ℕ) : ℝ) - Real.log 2 := by
          rw [Real.log_div (ne_of_gt hnrealpos) (by norm_num : (2 : ℝ) ≠ 0)]
        rw [hloghalf]
        linarith
      nlinarith
    have hoddlower := sum_inv_odd_ge_half_log hn2
    have hinner : (1 / 2 : ℝ) * (Real.log ((R : ℝ) / a) - 2) ≤
        ∑ b ∈ sgOddUpto (R / a), (1 : ℝ) / b := hinnerlog.trans hoddlower
    exact mul_le_mul_of_nonneg_left hinner (by positivity : 0 ≤ (1 : ℝ) / a)
  have hsum := Finset.sum_le_sum hpoint
  have halgebra :
      (∑ a ∈ sgOddUpto q,
        (1 : ℝ) / a * ((1 / 2 : ℝ) * (Real.log ((R : ℝ) / a) - 2))) =
        (1 / 2 : ℝ) * ((Real.log R - 2) * H - T) := by
    have hrewrite :
        (∑ a ∈ sgOddUpto q,
          (1 : ℝ) / a * ((1 / 2 : ℝ) * (Real.log ((R : ℝ) / a) - 2))) =
          ∑ a ∈ sgOddUpto q,
            (1 / 2 : ℝ) * ((Real.log R - 2) / a - Real.log a / a) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have hdata := Finset.mem_filter.mp ha
      have haI := Finset.mem_Icc.mp hdata.1
      have haposnat : 0 < a := haI.1
      have haposreal : (0 : ℝ) < a := by exact_mod_cast haposnat
      have hRposreal : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
      have hlogdiv : Real.log ((R : ℝ) / a) = Real.log R - Real.log a := by
        rw [Real.log_div (ne_of_gt hRposreal) (ne_of_gt haposreal)]
      rw [hlogdiv]
      ring
    rw [hrewrite]
    calc
      (∑ a ∈ sgOddUpto q,
          (1 / 2 : ℝ) * ((Real.log R - 2) / a - Real.log a / a)) =
          (1 / 2 : ℝ) *
            (∑ a ∈ sgOddUpto q,
              ((Real.log R - 2) / a - Real.log a / a)) := by
        rw [Finset.mul_sum]
      _ = (1 / 2 : ℝ) *
            ((∑ a ∈ sgOddUpto q, (Real.log R - 2) / a) -
              ∑ a ∈ sgOddUpto q, Real.log a / a) := by
        rw [Finset.sum_sub_distrib]
      _ = (1 / 2 : ℝ) * ((Real.log R - 2) * H - T) := by
        congr 1
        congr 1
        · calc
            (∑ a ∈ sgOddUpto q, (Real.log R - 2) / a) =
                ∑ a ∈ sgOddUpto q, (Real.log R - 2) * ((1 : ℝ) / a) := by
              refine Finset.sum_congr rfl fun a ha => ?_
              ring
            _ = (Real.log R - 2) * H := by
              dsimp [H]
              rw [← Finset.mul_sum]
  calc
    (1 / 2 : ℝ) * ((Real.log R - 2) * H - T) =
        ∑ a ∈ sgOddUpto q,
          (1 : ℝ) / a * ((1 / 2 : ℝ) * (Real.log ((R : ℝ) / a) - 2)) :=
      halgebra.symm
    _ ≤ ∑ a ∈ sgOddUpto q,
        (1 : ℝ) / a * (∑ b ∈ sgOddUpto (R / a), (1 : ℝ) / b) := hsum

/-- The integer square root is at least half the real square root once the
input is at least four. -/
lemma half_real_sqrt_le_nat_sqrt_cast {R : ℕ} (hR : 4 ≤ R) :
    √(R : ℝ) / 2 ≤ (Nat.sqrt R : ℝ) := by
  have hlt : √(R : ℝ) < (Nat.sqrt R : ℝ) + 1 :=
    Real.real_sqrt_lt_nat_sqrt_succ
  have h4 : √(4 : ℝ) = 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num : (0 : ℝ) ≤ 4)
      (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hRle : (4 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hr2 : 2 ≤ √(R : ℝ) := by
    have hs := Real.sqrt_le_sqrt hRle
    rwa [h4] at hs
  nlinarith

/-- The integer square root preserves half the logarithm up to a constant. -/
lemma half_log_sub_two_le_log_nat_sqrt_div_two {R : ℕ} (hR : 4 ≤ R) :
    Real.log R / 2 - 2 ≤ Real.log (((Nat.sqrt R : ℕ) : ℝ) / 2) := by
  have hq := half_real_sqrt_le_nat_sqrt_cast hR
  have hRpos : 0 < (R : ℝ) := by positivity
  have hrpos : 0 < √(R : ℝ) := Real.sqrt_pos.mpr hRpos
  have hqhalfpos : 0 < √(R : ℝ) / 4 := by positivity
  have hle : √(R : ℝ) / 4 ≤ ((Nat.sqrt R : ℕ) : ℝ) / 2 := by linarith
  have hlog := Real.log_le_log hqhalfpos hle
  have hlogsqrt : Real.log (√(R : ℝ)) = Real.log R / 2 :=
    Real.log_sqrt hRpos.le
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlogdiv : Real.log (√(R : ℝ) / 4) =
      Real.log R / 2 - 2 * Real.log 2 := by
    rw [Real.log_div (ne_of_gt hrpos) (by norm_num : (4 : ℝ) ≠ 0)]
    rw [hlogsqrt, hlog4]
  have hlog2lt : Real.log 2 < 1 := by
    have h2lt : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
    have hlt := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) h2lt
    rwa [Real.log_exp] at hlt
  linarith

/-- The logarithm of the integer square root is at most half the logarithm. -/
lemma log_nat_sqrt_le_half_log {R : ℕ} (hR : 1 ≤ R) :
    Real.log (Nat.sqrt R : ℝ) ≤ Real.log R / 2 := by
  have hqposnat : 0 < Nat.sqrt R := by
    rwa [Nat.sqrt_pos]
  have hqpos : 0 < (Nat.sqrt R : ℝ) := by positivity
  have hqle := Real.nat_sqrt_le_real_sqrt (a := R)
  have hlog := Real.log_le_log hqpos hqle
  have hRpos : 0 < (R : ℝ) := by positivity
  rwa [Real.log_sqrt hRpos.le] at hlog

/-- The weighted odd hyperbola sum has leading logarithmic coefficient `1/8`.
The lower-order constants are intentionally generous but completely explicit. -/
theorem eighth_log_sq_sub_four_log_sub_seven_le_sum_oddHyperbolaPairs
    {R : ℕ} (hR : 256 ≤ R) :
    (Real.log R) ^ 2 / 8 - 4 * Real.log R - 7 ≤
      ∑ p ∈ oddHyperbolaPairs R, (1 : ℝ) / (p.1 * p.2) := by
  classical
  let q : ℕ := Nat.sqrt R
  let H : ℝ := ∑ a ∈ sgOddUpto q, (1 : ℝ) / a
  let T : ℝ := oddLogDivSum q
  let L : ℝ := Real.log R
  have hq16 : 16 ≤ q := by
    dsimp [q]
    exact Nat.le_sqrt.mpr (by omega : 16 * 16 ≤ R)
  have hq1 : 1 ≤ q := by omega
  have hq2 : 2 ≤ q := by omega
  have hLpos : 0 < L := by
    dsimp [L]
    apply Real.log_pos
    have h256 : (256 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    norm_num at h256 ⊢
    linarith
  have hrect := half_log_sub_two_mul_recip_sub_logdiv_le_rectangle hR
  have hgeom := sum_oddHyperbolaPairs_eq_two_mul_rectangle_sub_sq R
  rw [sgOddSquareSide_eq_oddUpto_sqrt R] at hgeom
  change (1 / 2 : ℝ) * ((L - 2) * H - T) ≤ oddHyperbolaRectangleSum R at hrect
  have hE : (L - 2) * H - T - H ^ 2 ≤
      ∑ p ∈ oddHyperbolaPairs R, (1 : ℝ) / (p.1 * p.2) := by
    nlinarith
  have hsqrtlow := half_log_sub_two_le_log_nat_sqrt_div_two (R := R) (by omega : 4 ≤ R)
  have hHhalf := sum_inv_odd_ge_half_log (N := q) hq2
  change (1 / 2 : ℝ) * Real.log ((q : ℝ) / 2) ≤ H at hHhalf
  have hHlow : L / 4 - 1 ≤ H := by
    nlinarith
  have hHupperbase := sum_inv_odd_le_three_halves_add_half_log (N := q) hq1
  change H ≤ (3 / 2 : ℝ) + (1 / 2 : ℝ) * Real.log q at hHupperbase
  have hlogqle := log_nat_sqrt_le_half_log (R := R) (by omega : 1 ≤ R)
  have hqnonnegreal : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hlogqnonneg : 0 ≤ Real.log q := Real.log_nonneg hqnonnegreal
  have hHupper : H ≤ L / 4 + 3 / 2 := by
    nlinarith
  have hTupperbase :=
    oddLogDivSum_le_quarter_log_sq_add_two_log_add_five (N := q) hq1
  change T ≤ (Real.log q) ^ 2 / 4 + 2 * Real.log q + 5 at hTupperbase
  have hlogsq : (Real.log q) ^ 2 ≤ (L / 2) ^ 2 := by
    exact pow_le_pow_left₀ hlogqnonneg hlogqle 2
  have hTupper : T ≤ L ^ 2 / 16 + L + 5 := by
    nlinarith
  have hHnonneg : 0 ≤ H := by
    dsimp [H]
    refine Finset.sum_nonneg fun a ha => ?_
    positivity
  have hHsq : H ^ 2 ≤ (L / 4 + 3 / 2) ^ 2 := by
    exact pow_le_pow_left₀ hHnonneg hHupper 2
  have hlog2gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog256 : Real.log (256 : ℝ) = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = (2 : ℝ) ^ 8 by norm_num, Real.log_pow]
    norm_num
  have h256le : (256 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hlog256le : Real.log 256 ≤ L := by
    dsimp [L]
    exact Real.log_le_log (by norm_num) h256le
  have hL2nonneg : 0 ≤ L - 2 := by nlinarith
  have hprod : (L - 2) * (L / 4 - 1) ≤ (L - 2) * H :=
    mul_le_mul_of_nonneg_left hHlow hL2nonneg
  nlinarith

/-- The odd divisor sum satisfies the hyperbola lower bound requested for the
sharpened Sophie Germain denominator. -/
theorem eighth_log_sq_sub_four_log_sub_seven_le_sum_odd_tau_div
    {R : ℕ} (hR : 256 ≤ R) :
    (Real.log R) ^ 2 / 8 - 4 * Real.log R - 7 ≤
      ∑ n ∈ sgOddUpto R, (n.divisors.card : ℝ) / n := by
  have hhyp := eighth_log_sq_sub_four_log_sub_seven_le_sum_oddHyperbolaPairs hR
  rwa [sum_oddHyperbolaPairs_eq_sum_odd_tau_div R] at hhyp

/-- The sharpened hyperbola lower bound for the truncated Selberg denominator. -/
theorem truncatedSelbergDenominator_ge_hyperbola_log_sq
    (x z R : ℕ) (hz : R ≤ z) (hR : 256 ≤ R) :
    (Real.log R) ^ 2 / 8 - 4 * Real.log R - 7 ≤
      truncatedSelbergDenominator (sgBoundingSieve x z) R := by
  have hR1 : 1 ≤ R := by omega
  calc
    (Real.log R) ^ 2 / 8 - 4 * Real.log R - 7 ≤
        ∑ n ∈ sgOddUpto R, (n.divisors.card : ℝ) / n :=
      eighth_log_sq_sub_four_log_sub_seven_le_sum_odd_tau_div hR
    _ ≤ ∑ n ∈ Finset.Icc 1 R, sgH n := sum_h_ge_sum_tau_div_odd R
    _ ≤ truncatedSelbergDenominator (sgBoundingSieve x z) R :=
      sum_sgH_Icc_le_truncatedSelbergDenominator x z R hz hR1

/-- A clean positive denominator lower bound once `log R` is moderately large.
The explicit quadratic lower-order terms have been absorbed at the cost of
halving the leading `1/8` coefficient. -/
theorem truncatedSelbergDenominator_ge_sixteenth_log_sq_of_seventy_le_log
    (x z R : ℕ) (hz : R ≤ z) (hR : 256 ≤ R)
    (hlog : 70 ≤ Real.log R) :
    (Real.log R) ^ 2 / 16 ≤
      truncatedSelbergDenominator (sgBoundingSieve x z) R := by
  have hbase := truncatedSelbergDenominator_ge_hyperbola_log_sq x z R hz hR
  have hquad : (Real.log R) ^ 2 / 16 ≤
      (Real.log R) ^ 2 / 8 - 4 * Real.log R - 7 := by
    nlinarith
  exact hquad.trans hbase

end PsiQ2
