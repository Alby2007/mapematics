import PsiQ2.GeneralQ.Transition

/-!
# General-index sufficient transition

This module gives the `j = 1` sufficient transition for indices two through
six.  Each endpoint comparison is a shifted univariate polynomial certificate.
The uniform algebraic calculation also gives a certificate for every index,
but its two-variable expansion is too large for the default Lean heartbeat
limit; here the first five cases are split into separate small certificates.
-/

namespace PsiQ2

/-- Closed form of the family-A value at its index-`k` progression prime. -/
theorem qConfigValue_progression_closed_form {q k : ℕ}
    (hq : q.Prime) (hp : (2 * k * q + 1).Prime) :
    qConfigValue q (2 * k * q + 1) =
      (4 * (k : ℚ) ^ 2 * (q : ℚ) ^ 2 *
          ((q : ℚ) ^ 2 - q + 1) +
        (2 * k * (q : ℚ) + 1) *
          ((q : ℚ) ^ 4 - q ^ 3 + q ^ 2 - q + 1)) /
        ((4 * (k : ℚ) ^ 2 * (q : ℚ) ^ 2 + 2 * k * (q : ℚ) + 1) *
          ((q : ℚ) ^ 4 - q ^ 3 + q ^ 2 - q + 1)) := by
  rw [qConfigValue, u_prime_one_eq hp, sg_z_ratio_eq hq]
  set x : ℚ := (q : ℚ) with hxdef
  set z : ℚ := x ^ 2 - x + 1 with hzdef
  set W : ℚ := x ^ 4 - x ^ 3 + x ^ 2 - x + 1 with hWdef
  set U : ℚ := 4 * (k : ℚ) ^ 2 * x ^ 2 + 2 * (k : ℚ) * x + 1 with hUdef
  have hq2 : (2 : ℚ) ≤ q := by exact_mod_cast hq.two_le
  have hxpos : 0 < x := by rw [hxdef]; linarith
  have hz : z ≠ 0 := by
    rw [hzdef, hxdef]
    nlinarith [sq_nonneg ((q:ℚ)-1)]
  have hW : W ≠ 0 := by
    rw [hWdef, hxdef]
    nlinarith [sq_nonneg ((q:ℚ)^2-q), sq_nonneg ((q:ℚ)-1)]
  have hU : U ≠ 0 := by
    rw [hUdef, hxdef]
    positivity
  have hpcast : ((2 * k * q + 1 : ℕ) : ℚ) = 2 * (k : ℚ) * x + 1 := by
    rw [hxdef]
    norm_num
  rw [hpcast]
  have hUeq : (2 * (k : ℚ) * x + 1) ^ 2 - (2 * (k : ℚ) * x + 1) + 1 = U := by
    rw [hUdef]
    ring
  rw [hUeq]
  have hzW : (x ^ 2 - x + 1) / (x ^ 4 - x ^ 3 + x ^ 2 - x + 1) = z / W := by
    rw [hzdef, hWdef]
  rw [hzW]
  field_simp
  rw [hzdef, hWdef, hUdef]
  ring











/-- Endpoint certificate for the `j = 1`, index `2` transition. -/
theorem sgPairCurve_index2_endpoint_gt_qConfig {q : ℕ}
    (hq : q.Prime) (h0 : 3 ≤ q) (hp : (2 * 2 * q + 1).Prime) :
    qConfigValue q (2 * 2 * q + 1) < sgPairCurve ((2 * q - 6 : ℕ) : ℚ) := by
  rw [qConfigValue_progression_closed_form hq hp]
  set x : ℚ := (q : ℚ) with hxdef
  have hx0 : (3 : ℚ) ≤ x := by
    rw [hxdef]
    exact_mod_cast h0
  have hxpos : 0 < x := by linarith
  have hcast : ((2 * q - 6 : ℕ) : ℚ) = 2 * x - 6 := by
    have hsucc : (2 * q - 6) + 6 = 2 * q := Nat.sub_add_cancel (by omega)
    have hcastsum : (((2 * q - 6) + 6 : ℕ) : ℚ) = (2 * q : ℕ) := by
      exact_mod_cast hsucc
    rw [hxdef]
    norm_num at hcastsum ⊢
    linarith
  rw [sgPairCurve, hcast]
  set y : ℚ := 2 * x - 6 with hydef
  have hS1pos : 0 < y ^ 2 - y + 1 := by nlinarith [sq_nonneg (y - 1)]
  have hS2pos : 0 < 4 * y ^ 2 + 2 * y + 1 := by
    nlinarith [sq_nonneg (2 * y + 1 / 2)]
  have hA1pos : 0 < 16 * x ^ 2 + 4 * x + 1 := by positivity
  have hA2pos : 0 < x ^ 4 - x ^ 3 + x ^ 2 - x + 1 := by
    nlinarith [sq_nonneg (x ^ 2 - x), sq_nonneg (x - 1)]
  have hSdenne : (y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1) ≠ 0 :=
    mul_ne_zero (ne_of_gt hS1pos) (ne_of_gt hS2pos)
  have hAdenne : (16 * x ^ 2 + 4 * x + 1) *
      (x ^ 4 - x ^ 3 + x ^ 2 - x + 1) ≠ 0 :=
    mul_ne_zero (ne_of_gt hA1pos) (ne_of_gt hA2pos)
  have hdenpos : 0 < (y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1) *
      ((16 * x ^ 2 + 4 * x + 1) *
        (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) := by positivity
  have hdiff : (2 * y ^ 3 + 3 * y ^ 2 + y + 1) /
        ((y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1)) -
      (4 * (2 : ℚ) ^ 2 * x ^ 2 * (x ^ 2 - x + 1) +
        (2 * (2 : ℚ) * x + 1) *
          (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) /
        ((16 * x ^ 2 + 4 * x + 1) *
          (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) =
      (4160 * x ^ 7 - 39856 * x ^ 6 + 141040 * x ^ 5 - 226048 * x ^ 4 + 169280 * x ^ 3 - 59040 * x ^ 2 - 10368 * x - 6048) /
        ((y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1) *
          ((16 * x ^ 2 + 4 * x + 1) *
            (x ^ 4 - x ^ 3 + x ^ 2 - x + 1))) := by
    rw [div_sub_div _ _ hSdenne hAdenne]
    congr 1
    rw [hydef]
    ring
  have hnumpos : 0 < 4160 * x ^ 7 - 39856 * x ^ 6 + 141040 * x ^ 5 - 226048 * x ^ 4 + 169280 * x ^ 3 - 59040 * x ^ 2 - 10368 * x - 6048 := by
    set t : ℚ := x - 3 with htdef
    have ht : 0 ≤ t := by rw [htdef]; linarith
    have hshift : 4160 * x ^ 7 - 39856 * x ^ 6 + 141040 * x ^ 5 - 226048 * x ^ 4 + 169280 * x ^ 3 - 59040 * x ^ 2 - 10368 * x - 6048 = 4160 * t ^ 7 + 47504 * t ^ 6 + 209872 * t ^ 5 + 440192 * t ^ 4 + 421664 * t ^ 3 + 142128 * t ^ 2 + 32400 * t + 7776 := by
      rw [htdef]
      ring
    rw [hshift]
    positivity
  have hfracpos : 0 < (2 * y ^ 3 + 3 * y ^ 2 + y + 1) /
        ((y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1)) -
      (4 * (2 : ℚ) ^ 2 * x ^ 2 * (x ^ 2 - x + 1) +
        (2 * (2 : ℚ) * x + 1) *
          (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) /
        ((16 * x ^ 2 + 4 * x + 1) *
          (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) := by
    rw [hdiff]
    exact div_pos hnumpos hdenpos
  linarith


/-- Endpoint certificate for the `j = 1`, index `3` transition. -/
theorem sgPairCurve_index3_endpoint_gt_qConfig {q : ℕ}
    (hq : q.Prime) (h0 : 6 ≤ q) (hp : (2 * 3 * q + 1).Prime) :
    qConfigValue q (2 * 3 * q + 1) < sgPairCurve ((3 * q - 16 : ℕ) : ℚ) := by
  rw [qConfigValue_progression_closed_form hq hp]
  set x : ℚ := (q : ℚ) with hxdef
  have hx0 : (6 : ℚ) ≤ x := by
    rw [hxdef]
    exact_mod_cast h0
  have hxpos : 0 < x := by linarith
  have hcast : ((3 * q - 16 : ℕ) : ℚ) = 3 * x - 16 := by
    have hsucc : (3 * q - 16) + 16 = 3 * q := Nat.sub_add_cancel (by omega)
    have hcastsum : (((3 * q - 16) + 16 : ℕ) : ℚ) = (3 * q : ℕ) := by
      exact_mod_cast hsucc
    rw [hxdef]
    norm_num at hcastsum ⊢
    linarith
  rw [sgPairCurve, hcast]
  set y : ℚ := 3 * x - 16 with hydef
  have hS1pos : 0 < y ^ 2 - y + 1 := by nlinarith [sq_nonneg (y - 1)]
  have hS2pos : 0 < 4 * y ^ 2 + 2 * y + 1 := by
    nlinarith [sq_nonneg (2 * y + 1 / 2)]
  have hA1pos : 0 < 36 * x ^ 2 + 6 * x + 1 := by positivity
  have hA2pos : 0 < x ^ 4 - x ^ 3 + x ^ 2 - x + 1 := by
    nlinarith [sq_nonneg (x ^ 2 - x), sq_nonneg (x - 1)]
  have hSdenne : (y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1) ≠ 0 :=
    mul_ne_zero (ne_of_gt hS1pos) (ne_of_gt hS2pos)
  have hAdenne : (36 * x ^ 2 + 6 * x + 1) *
      (x ^ 4 - x ^ 3 + x ^ 2 - x + 1) ≠ 0 :=
    mul_ne_zero (ne_of_gt hA1pos) (ne_of_gt hA2pos)
  have hdenpos : 0 < (y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1) *
      ((36 * x ^ 2 + 6 * x + 1) *
        (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) := by positivity
  have hdiff : (2 * y ^ 3 + 3 * y ^ 2 + y + 1) /
        ((y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1)) -
      (4 * (3 : ℚ) ^ 2 * x ^ 2 * (x ^ 2 - x + 1) +
        (2 * (3 : ℚ) * x + 1) *
          (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) /
        ((36 * x ^ 2 + 6 * x + 1) *
          (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) =
      (71280 * x ^ 7 - 1183896 * x ^ 6 + 6960924 * x ^ 5 - 16747880 * x ^ 4 + 14736812 * x ^ 3 - 7662272 * x ^ 2 - 1186816 * x - 278528) /
        ((y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1) *
          ((36 * x ^ 2 + 6 * x + 1) *
            (x ^ 4 - x ^ 3 + x ^ 2 - x + 1))) := by
    rw [div_sub_div _ _ hSdenne hAdenne]
    congr 1
    rw [hydef]
    ring
  have hnumpos : 0 < 71280 * x ^ 7 - 1183896 * x ^ 6 + 6960924 * x ^ 5 - 16747880 * x ^ 4 + 14736812 * x ^ 3 - 7662272 * x ^ 2 - 1186816 * x - 278528 := by
    set t : ℚ := x - 6 with htdef
    have ht : 0 ≤ t := by rw [htdef]; linarith
    have hshift : 71280 * x ^ 7 - 1183896 * x ^ 6 + 6960924 * x ^ 5 - 16747880 * x ^ 4 + 14736812 * x ^ 3 - 7662272 * x ^ 2 - 1186816 * x - 278528 = 71280 * t ^ 7 + 1809864 * t ^ 6 + 18228348 * t ^ 5 + 91652800 * t ^ 4 + 237550412 * t ^ 3 + 300454744 * t ^ 2 + 178686800 * t + 40789024 := by
      rw [htdef]
      ring
    rw [hshift]
    positivity
  have hfracpos : 0 < (2 * y ^ 3 + 3 * y ^ 2 + y + 1) /
        ((y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1)) -
      (4 * (3 : ℚ) ^ 2 * x ^ 2 * (x ^ 2 - x + 1) +
        (2 * (3 : ℚ) * x + 1) *
          (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) /
        ((36 * x ^ 2 + 6 * x + 1) *
          (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) := by
    rw [hdiff]
    exact div_pos hnumpos hdenpos
  linarith


/-- Endpoint certificate for the `j = 1`, index `4` transition. -/
theorem sgPairCurve_index4_endpoint_gt_qConfig {q : ℕ}
    (hq : q.Prime) (h0 : 8 ≤ q) (hp : (2 * 4 * q + 1).Prime) :
    qConfigValue q (2 * 4 * q + 1) < sgPairCurve ((4 * q - 30 : ℕ) : ℚ) := by
  rw [qConfigValue_progression_closed_form hq hp]
  set x : ℚ := (q : ℚ) with hxdef
  have hx0 : (8 : ℚ) ≤ x := by
    rw [hxdef]
    exact_mod_cast h0
  have hxpos : 0 < x := by linarith
  have hcast : ((4 * q - 30 : ℕ) : ℚ) = 4 * x - 30 := by
    have hsucc : (4 * q - 30) + 30 = 4 * q := Nat.sub_add_cancel (by omega)
    have hcastsum : (((4 * q - 30) + 30 : ℕ) : ℚ) = (4 * q : ℕ) := by
      exact_mod_cast hsucc
    rw [hxdef]
    norm_num at hcastsum ⊢
    linarith
  rw [sgPairCurve, hcast]
  set y : ℚ := 4 * x - 30 with hydef
  have hS1pos : 0 < y ^ 2 - y + 1 := by nlinarith [sq_nonneg (y - 1)]
  have hS2pos : 0 < 4 * y ^ 2 + 2 * y + 1 := by
    nlinarith [sq_nonneg (2 * y + 1 / 2)]
  have hA1pos : 0 < 64 * x ^ 2 + 8 * x + 1 := by positivity
  have hA2pos : 0 < x ^ 4 - x ^ 3 + x ^ 2 - x + 1 := by
    nlinarith [sq_nonneg (x ^ 2 - x), sq_nonneg (x - 1)]
  have hSdenne : (y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1) ≠ 0 :=
    mul_ne_zero (ne_of_gt hS1pos) (ne_of_gt hS2pos)
  have hAdenne : (64 * x ^ 2 + 8 * x + 1) *
      (x ^ 4 - x ^ 3 + x ^ 2 - x + 1) ≠ 0 :=
    mul_ne_zero (ne_of_gt hA1pos) (ne_of_gt hA2pos)
  have hdenpos : 0 < (y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1) *
      ((64 * x ^ 2 + 8 * x + 1) *
        (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) := by positivity
  have hdiff : (2 * y ^ 3 + 3 * y ^ 2 + y + 1) /
        ((y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1)) -
      (4 * (4 : ℚ) ^ 2 * x ^ 2 * (x ^ 2 - x + 1) +
        (2 * (4 : ℚ) * x + 1) *
          (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) /
        ((64 * x ^ 2 + 8 * x + 1) *
          (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) =
      (530944 * x ^ 7 - 12303552 * x ^ 6 + 99245440 * x ^ 5 - 311606112 * x ^ 4 + 289365856 * x ^ 3 - 178788960 * x ^ 2 - 21664800 * x - 3348000) /
        ((y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1) *
          ((64 * x ^ 2 + 8 * x + 1) *
            (x ^ 4 - x ^ 3 + x ^ 2 - x + 1))) := by
    rw [div_sub_div _ _ hSdenne hAdenne]
    congr 1
    rw [hydef]
    ring
  have hnumpos : 0 < 530944 * x ^ 7 - 12303552 * x ^ 6 + 99245440 * x ^ 5 - 311606112 * x ^ 4 + 289365856 * x ^ 3 - 178788960 * x ^ 2 - 21664800 * x - 3348000 := by
    set t : ℚ := x - 8 with htdef
    have ht : 0 ≤ t := by rw [htdef]; linarith
    have hshift : 530944 * x ^ 7 - 12303552 * x ^ 6 + 99245440 * x ^ 5 - 311606112 * x ^ 4 + 289365856 * x ^ 3 - 178788960 * x ^ 2 - 21664800 * x - 3348000 = 530944 * t ^ 7 + 17429312 * t ^ 6 + 222263680 * t ^ 5 + 1361318048 * t ^ 4 + 3962811232 * t ^ 3 + 4673095328 * t ^ 2 + 2362985952 * t + 440037600 := by
      rw [htdef]
      ring
    rw [hshift]
    positivity
  have hfracpos : 0 < (2 * y ^ 3 + 3 * y ^ 2 + y + 1) /
        ((y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1)) -
      (4 * (4 : ℚ) ^ 2 * x ^ 2 * (x ^ 2 - x + 1) +
        (2 * (4 : ℚ) * x + 1) *
          (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) /
        ((64 * x ^ 2 + 8 * x + 1) *
          (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) := by
    rw [hdiff]
    exact div_pos hnumpos hdenpos
  linarith


/-- Endpoint certificate for the `j = 1`, index `5` transition. -/
theorem sgPairCurve_index5_endpoint_gt_qConfig {q : ℕ}
    (hq : q.Prime) (h0 : 10 ≤ q) (hp : (2 * 5 * q + 1).Prime) :
    qConfigValue q (2 * 5 * q + 1) < sgPairCurve ((5 * q - 48 : ℕ) : ℚ) := by
  rw [qConfigValue_progression_closed_form hq hp]
  set x : ℚ := (q : ℚ) with hxdef
  have hx0 : (10 : ℚ) ≤ x := by
    rw [hxdef]
    exact_mod_cast h0
  have hxpos : 0 < x := by linarith
  have hcast : ((5 * q - 48 : ℕ) : ℚ) = 5 * x - 48 := by
    have hsucc : (5 * q - 48) + 48 = 5 * q := Nat.sub_add_cancel (by omega)
    have hcastsum : (((5 * q - 48) + 48 : ℕ) : ℚ) = (5 * q : ℕ) := by
      exact_mod_cast hsucc
    rw [hxdef]
    norm_num at hcastsum ⊢
    linarith
  rw [sgPairCurve, hcast]
  set y : ℚ := 5 * x - 48 with hydef
  have hS1pos : 0 < y ^ 2 - y + 1 := by nlinarith [sq_nonneg (y - 1)]
  have hS2pos : 0 < 4 * y ^ 2 + 2 * y + 1 := by
    nlinarith [sq_nonneg (2 * y + 1 / 2)]
  have hA1pos : 0 < 100 * x ^ 2 + 10 * x + 1 := by positivity
  have hA2pos : 0 < x ^ 4 - x ^ 3 + x ^ 2 - x + 1 := by
    nlinarith [sq_nonneg (x ^ 2 - x), sq_nonneg (x - 1)]
  have hSdenne : (y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1) ≠ 0 :=
    mul_ne_zero (ne_of_gt hS1pos) (ne_of_gt hS2pos)
  have hAdenne : (100 * x ^ 2 + 10 * x + 1) *
      (x ^ 4 - x ^ 3 + x ^ 2 - x + 1) ≠ 0 :=
    mul_ne_zero (ne_of_gt hA1pos) (ne_of_gt hA2pos)
  have hdenpos : 0 < (y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1) *
      ((100 * x ^ 2 + 10 * x + 1) *
        (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) := by positivity
  have hdiff : (2 * y ^ 3 + 3 * y ^ 2 + y + 1) /
        ((y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1)) -
      (4 * (5 : ℚ) ^ 2 * x ^ 2 * (x ^ 2 - x + 1) +
        (2 * (5 : ℚ) * x + 1) *
          (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) /
        ((100 * x ^ 2 + 10 * x + 1) *
          (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) =
      (2522000 * x ^ 7 - 74462200 * x ^ 6 + 758228980 * x ^ 5 - 2916451312 * x ^ 4 + 2777733812 * x ^ 3 - 1893045312 * x ^ 2 - 186098688 * x - 21676032) /
        ((y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1) *
          ((100 * x ^ 2 + 10 * x + 1) *
            (x ^ 4 - x ^ 3 + x ^ 2 - x + 1))) := by
    rw [div_sub_div _ _ hSdenne hAdenne]
    congr 1
    rw [hydef]
    ring
  have hnumpos : 0 < 2522000 * x ^ 7 - 74462200 * x ^ 6 + 758228980 * x ^ 5 - 2916451312 * x ^ 4 + 2777733812 * x ^ 3 - 1893045312 * x ^ 2 - 186098688 * x - 21676032 := by
    set t : ℚ := x - 10 with htdef
    have ht : 0 ≤ t := by rw [htdef]; linarith
    have hshift : 2522000 * x ^ 7 - 74462200 * x ^ 6 + 758228980 * x ^ 5 - 2916451312 * x ^ 4 + 2777733812 * x ^ 3 - 1893045312 * x ^ 2 - 186098688 * x - 21676032 = 2522000 * t ^ 7 + 102077800 * t ^ 6 + 1586696980 * t ^ 5 + 11571697688 * t ^ 4 + 37804661332 * t ^ 3 + 40727981848 * t ^ 2 + 17596890672 * t + 2731497888 := by
      rw [htdef]
      ring
    rw [hshift]
    positivity
  have hfracpos : 0 < (2 * y ^ 3 + 3 * y ^ 2 + y + 1) /
        ((y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1)) -
      (4 * (5 : ℚ) ^ 2 * x ^ 2 * (x ^ 2 - x + 1) +
        (2 * (5 : ℚ) * x + 1) *
          (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) /
        ((100 * x ^ 2 + 10 * x + 1) *
          (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) := by
    rw [hdiff]
    exact div_pos hnumpos hdenpos
  linarith


/-- Endpoint certificate for the `j = 1`, index `6` transition. -/
theorem sgPairCurve_index6_endpoint_gt_qConfig {q : ℕ}
    (hq : q.Prime) (h0 : 12 ≤ q) (hp : (2 * 6 * q + 1).Prime) :
    qConfigValue q (2 * 6 * q + 1) < sgPairCurve ((6 * q - 70 : ℕ) : ℚ) := by
  rw [qConfigValue_progression_closed_form hq hp]
  set x : ℚ := (q : ℚ) with hxdef
  have hx0 : (12 : ℚ) ≤ x := by
    rw [hxdef]
    exact_mod_cast h0
  have hxpos : 0 < x := by linarith
  have hcast : ((6 * q - 70 : ℕ) : ℚ) = 6 * x - 70 := by
    have hsucc : (6 * q - 70) + 70 = 6 * q := Nat.sub_add_cancel (by omega)
    have hcastsum : (((6 * q - 70) + 70 : ℕ) : ℚ) = (6 * q : ℕ) := by
      exact_mod_cast hsucc
    rw [hxdef]
    norm_num at hcastsum ⊢
    linarith
  rw [sgPairCurve, hcast]
  set y : ℚ := 6 * x - 70 with hydef
  have hS1pos : 0 < y ^ 2 - y + 1 := by nlinarith [sq_nonneg (y - 1)]
  have hS2pos : 0 < 4 * y ^ 2 + 2 * y + 1 := by
    nlinarith [sq_nonneg (2 * y + 1 / 2)]
  have hA1pos : 0 < 144 * x ^ 2 + 12 * x + 1 := by positivity
  have hA2pos : 0 < x ^ 4 - x ^ 3 + x ^ 2 - x + 1 := by
    nlinarith [sq_nonneg (x ^ 2 - x), sq_nonneg (x - 1)]
  have hSdenne : (y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1) ≠ 0 :=
    mul_ne_zero (ne_of_gt hS1pos) (ne_of_gt hS2pos)
  have hAdenne : (144 * x ^ 2 + 12 * x + 1) *
      (x ^ 4 - x ^ 3 + x ^ 2 - x + 1) ≠ 0 :=
    mul_ne_zero (ne_of_gt hA1pos) (ne_of_gt hA2pos)
  have hdenpos : 0 < (y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1) *
      ((144 * x ^ 2 + 12 * x + 1) *
        (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) := by positivity
  have hdiff : (2 * y ^ 3 + 3 * y ^ 2 + y + 1) /
        ((y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1)) -
      (4 * (6 : ℚ) ^ 2 * x ^ 2 * (x ^ 2 - x + 1) +
        (2 * (6 : ℚ) * x + 1) *
          (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) /
        ((144 * x ^ 2 + 12 * x + 1) *
          (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) =
      (9014976 * x ^ 7 - 322417584 * x ^ 6 + 3953403504 * x ^ 5 - 17946567680 * x ^ 4 + 17335482944 * x ^ 3 - 12593971040 * x ^ 2 - 1038251200 * x - 97412000) /
        ((y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1) *
          ((144 * x ^ 2 + 12 * x + 1) *
            (x ^ 4 - x ^ 3 + x ^ 2 - x + 1))) := by
    rw [div_sub_div _ _ hSdenne hAdenne]
    congr 1
    rw [hydef]
    ring
  have hnumpos : 0 < 9014976 * x ^ 7 - 322417584 * x ^ 6 + 3953403504 * x ^ 5 - 17946567680 * x ^ 4 + 17335482944 * x ^ 3 - 12593971040 * x ^ 2 - 1038251200 * x - 97412000 := by
    set t : ℚ := x - 12 with htdef
    have ht : 0 ≤ t := by rw [htdef]; linarith
    have hshift : 9014976 * x ^ 7 - 322417584 * x ^ 6 + 3953403504 * x ^ 5 - 17946567680 * x ^ 4 + 17335482944 * x ^ 3 - 12593971040 * x ^ 2 - 1038251200 * x - 97412000 = 9014976 * t ^ 7 + 434840400 * t ^ 6 + 8000624880 * t ^ 5 + 68061409600 * t ^ 4 + 248758558784 * t ^ 3 + 243200829856 * t ^ 2 + 90979669568 * t + 12041579872 := by
      rw [htdef]
      ring
    rw [hshift]
    positivity
  have hfracpos : 0 < (2 * y ^ 3 + 3 * y ^ 2 + y + 1) /
        ((y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1)) -
      (4 * (6 : ℚ) ^ 2 * x ^ 2 * (x ^ 2 - x + 1) +
        (2 * (6 : ℚ) * x + 1) *
          (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) /
        ((144 * x ^ 2 + 12 * x + 1) *
          (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) := by
    rw [hdiff]
    exact div_pos hnumpos hdenpos
  linarith


/-- With the family-A prime fixed by the index, an endpoint excess for a
Sophie Germain prime forces the configuration maximum to be attained in
family B.  The endpoint comparison is supplied as a hypothesis so that the
finite-index certificates can be inserted separately. -/
lemma familyB_wins_of_endpoint_gt {q k ℓ : ℕ} {c : ℚ}
    (hq : q.Prime) (hqodd : q ≠ 2) (hindex : primeIndex q = k)
    (hℓ : ℓ.Prime) (hqℓ : q < ℓ) (hpℓ : (2 * ℓ + 1).Prime)
    (hle : ℓ ≤ k * q - 2 * (k ^ 2 - 1))
    (hc : IsConfigMax q c)
    (hend : qConfigValue q (2 * k * q + 1) <
      sgPairCurve ((k * q - 2 * (k ^ 2 - 1) : ℕ) : ℚ)) :
    ∃ L p : ℕ, L.Prime ∧ q < L ∧ p.Prime ∧ L ∣ p - 1 ∧
      c = sgConfigValue L p := by
  have hq0 : q ≠ 0 := hq.ne_zero
  have hpprog : (2 * k * q + 1).Prime := by
    have h := primeIndex_prime hq0
    rw [hindex] at h
    have hexpr : 2 * q * k + 1 = 2 * k * q + 1 := by ring
    rwa [hexpr] at h
  have hfam : familyAPrime q = 2 * k * q + 1 := by
    unfold familyAPrime
    rw [hindex]
    ring
  have hpA : (familyAPrime q).Prime := by
    rw [hfam]
    exact hpprog
  have hdvdA : q ∣ familyAPrime q - 1 := familyAPrime_dvd_pred hq0
  have hAconf : IsGeneralQConfigurationValue q
      (qConfigValue q (familyAPrime q)) :=
    Or.inl ⟨familyAPrime q, hpA, hdvdA, rfl⟩
  have hdvdℓ : ℓ ∣ 2 * ℓ + 1 - 1 := by
    use 2
    omega
  have hBconf : IsGeneralQConfigurationValue q (sgConfigValue ℓ (2 * ℓ + 1)) :=
    Or.inr ⟨ℓ, 2 * ℓ + 1, hℓ, hqℓ, hpℓ, hdvdℓ, rfl⟩
  have hB_le_c : sgConfigValue ℓ (2 * ℓ + 1) ≤ c := hc.2 _ hBconf
  have hmono : sgPairCurve ((k * q - 2 * (k ^ 2 - 1) : ℕ)) ≤ sgPairCurve ℓ :=
    sgPairCurve_antitone (a := ℓ) (b := k * q - 2 * (k ^ 2 - 1)) hℓ.pos hle
  have hcurve : sgConfigValue ℓ (2 * ℓ + 1) = sgPairCurve ℓ :=
    sgConfigValue_two_mul_add_one_closed_form hℓ hpℓ
  have hgt : qConfigValue q (familyAPrime q) < sgConfigValue ℓ (2 * ℓ + 1) := by
    rw [hcurve]
    rw [hfam]
    exact lt_of_lt_of_le hend hmono
  have hcand := configMax_eq_candidates hq hqodd hc
  rcases hcand with hAeq | hBcase
  · have hB_le_A : sgConfigValue ℓ (2 * ℓ + 1) ≤ qConfigValue q (familyAPrime q) := by
      rw [← hAeq]
      exact hB_le_c
    exact False.elim ((not_lt_of_ge hB_le_A) hgt)
  · obtain ⟨j, L, hjpos, hjk, hLwit, hLmin, hceq⟩ := hBcase
    obtain ⟨hLprime, hqL, hpL, hsmall⟩ := hLwit
    have hdvdL : L ∣ 2 * L * j + 1 - 1 := by
      use 2 * j
      rw [Nat.add_sub_cancel]
      ring
    exact ⟨L, 2 * L * j + 1, hLprime, hqL, hpL, hdvdL, hceq⟩

/-- The `j = 1` sufficient transition rule for indices two through six.
A uniform bound `q ≥ 12` covers all five shifted-polynomial certificates. -/
theorem familyB_wins_of_sg_prime_le {q k ℓ : ℕ} {c : ℚ}
    (hq : q.Prime) (hk2 : 2 ≤ k) (hk6 : k ≤ 6) (h12 : 12 ≤ q)
    (hindex : primeIndex q = k)
    (hℓ : ℓ.Prime) (hqℓ : q < ℓ) (hpℓ : (2 * ℓ + 1).Prime)
    (hle : ℓ ≤ k * q - 2 * (k ^ 2 - 1))
    (hc : IsConfigMax q c) :
    ∃ L p : ℕ, L.Prime ∧ q < L ∧ p.Prime ∧ L ∣ p - 1 ∧
      c = sgConfigValue L p := by
  have hqodd : q ≠ 2 := by omega
  have hq0 : q ≠ 0 := hq.ne_zero
  have hpprog : (2 * k * q + 1).Prime := by
    have h := primeIndex_prime hq0
    rw [hindex] at h
    have hexpr : 2 * q * k + 1 = 2 * k * q + 1 := by ring
    rwa [hexpr] at h
  interval_cases k
  · exact familyB_wins_of_endpoint_gt hq hqodd hindex hℓ hqℓ hpℓ hle hc
      (sgPairCurve_index2_endpoint_gt_qConfig hq (by omega) hpprog)
  · exact familyB_wins_of_endpoint_gt hq hqodd hindex hℓ hqℓ hpℓ hle hc
      (sgPairCurve_index3_endpoint_gt_qConfig hq (by omega) hpprog)
  · exact familyB_wins_of_endpoint_gt hq hqodd hindex hℓ hqℓ hpℓ hle hc
      (sgPairCurve_index4_endpoint_gt_qConfig hq (by omega) hpprog)
  · exact familyB_wins_of_endpoint_gt hq hqodd hindex hℓ hqℓ hpℓ hle hc
      (sgPairCurve_index5_endpoint_gt_qConfig hq (by omega) hpprog)
  · exact familyB_wins_of_endpoint_gt hq hqodd hindex hℓ hqℓ hpℓ hle hc
      (sgPairCurve_index6_endpoint_gt_qConfig hq (by omega) hpprog)

end PsiQ2
