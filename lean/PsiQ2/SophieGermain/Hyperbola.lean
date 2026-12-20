import PsiQ2.SophieGermain.DenominatorBound

/-! 
# The weighted odd hyperbola identity

This file gives the exact finite rectangle decomposition underlying the
hyperbola estimate for the odd divisor sum.  No analytic estimates are used
here: the main identity is purely combinatorial.
-/
import Mathlib.Tactic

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

end PsiQ2
