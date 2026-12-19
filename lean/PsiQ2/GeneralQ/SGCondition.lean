import PsiQ2.GeneralQ.MaximalHypotheses

/-!
# The prime condition for the general-`q` theorem

This module isolates the arithmetic input `SGCondition` and proves the uniform
Step-1 threshold inequality from it.  No general proof of the condition is
claimed: the corresponding Sophie Germain interval statement is open.
-/

namespace PsiQ2

/-- The prime arithmetic input needed for the general-`q` theorem in the
Step-1 comparison.  The stronger uniform statement that every interval
`(q, 2q)` contains a Sophie Germain prime is an open problem: in particular it
would imply that there are infinitely many Sophie Germain primes. -/
def SGCondition (q : ℕ) : Prop :=
  (2 * q + 1).Prime ∨ (4 * q + 1).Prime ∨
    ∃ ℓ : ℕ, ℓ.Prime ∧ q < ℓ ∧ ℓ < 2 * q ∧ (2 * ℓ + 1).Prime

/-- A Sophie Germain prime in `(q, 2q)` immediately gives `SGCondition q`. -/
theorem sgCondition_of_sg_prime_in_interval {q : ℕ}
    (h : ∃ ℓ : ℕ, ℓ.Prime ∧ q < ℓ ∧ ℓ < 2 * q ∧ (2 * ℓ + 1).Prime) :
    SGCondition q :=
  Or.inr (Or.inr h)

/-- Closed form of the cyclic prime-power configuration value at `p = 4q+1`. -/
theorem qConfigValue_four_mul_add_one_closed_form {q : ℕ}
    (hq : q.Prime) (hp : (4 * q + 1).Prime) :
    qConfigValue q (4 * q + 1) =
      (4 * (q : ℚ) ^ 5 + 13 * q ^ 4 - 13 * q ^ 3 + 13 * q ^ 2 + 3 * q + 1) /
        ((16 * (q : ℚ) ^ 2 + 4 * q + 1) *
          ((q : ℚ) ^ 4 - q ^ 3 + q ^ 2 - q + 1)) := by
  rw [qConfigValue, u_prime_one_eq hp, sg_z_ratio_eq hq]
  set x : ℚ := (q : ℚ) with hxdef
  set A : ℚ := x ^ 2 - x + 1 with hAdef
  set D : ℚ := x ^ 4 - x ^ 3 + x ^ 2 - x + 1 with hDdef
  set U : ℚ := 16 * x ^ 2 + 4 * x + 1 with hUdef
  have hA : A ≠ 0 := by
    rw [hAdef, hxdef]
    have hq2 : (2 : ℚ) ≤ q := by exact_mod_cast hq.two_le
    nlinarith
  have hD : D ≠ 0 := by
    rw [hDdef, hxdef]
    have hq2 : (2 : ℚ) ≤ q := by exact_mod_cast hq.two_le
    nlinarith [sq_nonneg ((q:ℚ)^2-q), sq_nonneg ((q:ℚ)-1)]
  have hU : U ≠ 0 := by
    rw [hUdef, hxdef]
    positivity
  have hpcast : ((4 * q + 1 : ℕ) : ℚ) = 4 * x + 1 := by
    rw [hxdef]
    norm_num
  rw [hpcast]
  have hUeq : (4 * x + 1) ^ 2 - (4 * x + 1) + 1 = U := by
    rw [hUdef]
    ring
  rw [hUeq]
  field_simp
  rw [hAdef, hDdef, hUdef]
  ring

/-- The shifted-polynomial comparison for the `p = 4q+1` configuration. -/
theorem qConfigValue_four_mul_add_one_gt_threshold {q : ℕ}
    (hq : q.Prime) (h5 : 5 ≤ q) (hp : (4 * q + 1).Prime) :
    ((q : ℚ) + 3) / (4 * q * (q + 2)) < qConfigValue q (4 * q + 1) := by
  rw [qConfigValue_four_mul_add_one_closed_form hq hp]
  set x : ℚ := (q : ℚ) with hxdef
  set D : ℚ := x ^ 4 - x ^ 3 + x ^ 2 - x + 1 with hDdef
  set U : ℚ := 16 * x ^ 2 + 4 * x + 1 with hUdef
  set N0 : ℚ := 4 * x ^ 5 + 13 * x ^ 4 - 13 * x ^ 3 + 13 * x ^ 2 + 3 * x + 1 with hN0def
  have hx5 : (5 : ℚ) ≤ x := by
    rw [hxdef]
    exact_mod_cast h5
  have hxpos : 0 < x := by linarith
  have hDpos : 0 < D := by
    rw [hDdef]
    nlinarith [sq_nonneg (x^2-x), sq_nonneg (x-1)]
  have hUpos : 0 < U := by
    rw [hUdef]
    positivity
  have hDne : D ≠ 0 := ne_of_gt hDpos
  have hUne : U ≠ 0 := ne_of_gt hUpos
  have hdenpos : 0 < 4 * x * (x + 2) * U * D := by positivity
  have hdiff : N0 / (U * D) - (x + 3) / (4 * x * (x + 2)) =
      (48 * x ^ 6 + 75 * x ^ 5 - 78 * x ^ 4 + 142 * x ^ 3 -
        14 * x ^ 2 - 2 * x - 3) /
        (4 * x * (x + 2) * U * D) := by
    field_simp
    rw [hN0def, hUdef, hDdef]
    ring
  have hnumpos : 0 < 48 * x ^ 6 + 75 * x ^ 5 - 78 * x ^ 4 + 142 * x ^ 3 -
      14 * x ^ 2 - 2 * x - 3 := by
    set t : ℚ := x - 5 with htdef
    have ht : 0 ≤ t := by rw [htdef]; linarith
    have hshift : 48 * x ^ 6 + 75 * x ^ 5 - 78 * x ^ 4 + 142 * x ^ 3 -
        14 * x ^ 2 - 2 * x - 3 =
        48 * t ^ 6 + 1515 * t ^ 5 + 19797 * t ^ 4 + 137332 * t ^ 3 +
          534166 * t ^ 2 + 1105883 * t + 953012 := by
      rw [htdef]
      ring
    rw [hshift]
    positivity
  have hfracpos : 0 < N0 / (U * D) - (x + 3) / (4 * x * (x + 2)) := by
    rw [hdiff]
    exact div_pos hnumpos hdenpos
  have htarget : (x + 3) / (4 * x * (x + 2)) < N0 / (U * D) := by linarith
  simpa [hxdef, hN0def, hUdef, hDdef] using htarget


/-- The rational curve giving the faithful configuration value at
`p = 2ℓ+1`. -/
def sgPairCurve (x : ℚ) : ℚ :=
  (2 * x ^ 3 + 3 * x ^ 2 + x + 1) /
    ((x ^ 2 - x + 1) * (4 * x ^ 2 + 2 * x + 1))

/-- Closed form of the faithful configuration value at `p = 2ℓ+1`. -/
theorem sgConfigValue_two_mul_add_one_closed_form {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hp : (2 * ℓ + 1).Prime) :
    sgConfigValue ℓ (2 * ℓ + 1) = sgPairCurve ℓ := by
  rw [sgConfigValue, sgPairCurve, u_prime_one_eq hp, psiC_prime_rat hℓ]
  set x : ℚ := (ℓ : ℚ) with hxdef
  set A : ℚ := x ^ 2 - x + 1 with hAdef
  set U : ℚ := 4 * x ^ 2 + 2 * x + 1 with hUdef
  have hA : A ≠ 0 := by
    rw [hAdef, hxdef]
    have hℓ2 : (2 : ℚ) ≤ ℓ := by exact_mod_cast hℓ.two_le
    nlinarith
  have hU : U ≠ 0 := by
    rw [hUdef, hxdef]
    positivity
  have hpcast : ((2 * ℓ + 1 : ℕ) : ℚ) = 2 * x + 1 := by
    rw [hxdef]
    norm_num
  rw [hpcast]
  have hUeq : (2 * x + 1) ^ 2 - (2 * x + 1) + 1 = U := by
    rw [hUdef]
    ring
  rw [hUeq]
  field_simp
  rw [hAdef, hUdef]
  ring

/-- The faithful `p = 2ℓ+1` configuration curve strictly decreases at each
positive integer step. -/
theorem sgPairCurve_succ_lt (n : ℕ) (hn : 0 < n) :
    sgPairCurve ((n + 1 : ℕ)) < sgPairCurve n := by
  rw [sgPairCurve, sgPairCurve]
  set x : ℚ := (n : ℚ) with hxdef
  have hxpos : 0 < x := by
    rw [hxdef]
    exact_mod_cast hn
  have hx1 : (1 : ℚ) ≤ x := by
    rw [hxdef]
    exact_mod_cast hn
  have hA0 : 0 < x ^ 2 - x + 1 := by nlinarith [sq_nonneg (x - 1)]
  have hA1 : 0 < (x + 1) ^ 2 - (x + 1) + 1 := by
    nlinarith [sq_nonneg (x + 1 / 2)]
  have hU0 : 0 < 4 * x ^ 2 + 2 * x + 1 := by
    nlinarith [sq_nonneg (2 * x + 1 / 2)]
  have hU1 : 0 < 4 * (x + 1) ^ 2 + 2 * (x + 1) + 1 := by
    nlinarith [sq_nonneg (2 * x + 5 / 2)]
  have hdenpos : 0 < (x ^ 2 - x + 1) * (4 * x ^ 2 + 2 * x + 1) *
      (((x + 1) ^ 2 - (x + 1) + 1) * (4 * (x + 1) ^ 2 + 2 * (x + 1) + 1)) := by
    positivity
  have hA0ne : x ^ 2 - x + 1 ≠ 0 := ne_of_gt hA0
  have hA1ne : (x + 1) ^ 2 - (x + 1) + 1 ≠ 0 := ne_of_gt hA1
  have hU0ne : 4 * x ^ 2 + 2 * x + 1 ≠ 0 := ne_of_gt hU0
  have hU1ne : 4 * (x + 1) ^ 2 + 2 * (x + 1) + 1 ≠ 0 := ne_of_gt hU1
  have hA1sne : x ^ 2 + x + 1 ≠ 0 := by
    have hrewrite : (x + 1) ^ 2 - (x + 1) + 1 = x ^ 2 + x + 1 := by ring
    rwa [hrewrite] at hA1ne
  have hU1sne : 4 * x ^ 2 + 10 * x + 7 ≠ 0 := by
    have hrewrite : 4 * (x + 1) ^ 2 + 2 * (x + 1) + 1 = 4 * x ^ 2 + 10 * x + 7 := by ring
    rwa [hrewrite] at hU1ne
  have hdiff : (2 * x ^ 3 + 3 * x ^ 2 + x + 1) /
        ((x ^ 2 - x + 1) * (4 * x ^ 2 + 2 * x + 1)) -
      (2 * (x + 1) ^ 3 + 3 * (x + 1) ^ 2 + (x + 1) + 1) /
        (((x + 1) ^ 2 - (x + 1) + 1) * (4 * (x + 1) ^ 2 + 2 * (x + 1) + 1)) =
      (4 * x * (2 * x ^ 5 + 12 * x ^ 4 + 21 * x ^ 3 + 16 * x ^ 2 + 4 * x + 1)) /
        ((x ^ 2 - x + 1) * (4 * x ^ 2 + 2 * x + 1) *
          (((x + 1) ^ 2 - (x + 1) + 1) * (4 * (x + 1) ^ 2 + 2 * (x + 1) + 1))) := by
    have hD0ne : (x ^ 2 - x + 1) * (4 * x ^ 2 + 2 * x + 1) ≠ 0 :=
      mul_ne_zero hA0ne hU0ne
    have hD1ne : ((x + 1) ^ 2 - (x + 1) + 1) *
        (4 * (x + 1) ^ 2 + 2 * (x + 1) + 1) ≠ 0 :=
      mul_ne_zero hA1ne hU1ne
    rw [div_sub_div _ _ hD0ne hD1ne]
    congr 1
    ring
  have hnumpos : 0 < 4 * x * (2 * x ^ 5 + 12 * x ^ 4 + 21 * x ^ 3 +
      16 * x ^ 2 + 4 * x + 1) := by positivity
  have hfracpos : 0 < (2 * x ^ 3 + 3 * x ^ 2 + x + 1) /
        ((x ^ 2 - x + 1) * (4 * x ^ 2 + 2 * x + 1)) -
      (2 * (x + 1) ^ 3 + 3 * (x + 1) ^ 2 + (x + 1) + 1) /
        (((x + 1) ^ 2 - (x + 1) + 1) * (4 * (x + 1) ^ 2 + 2 * (x + 1) + 1)) := by
    rw [hdiff]
    exact div_pos hnumpos hdenpos
  have hnatcast : ((n + 1 : ℕ) : ℚ) = x + 1 := by
    rw [hxdef]
    norm_num
  rw [hnatcast]
  linarith

/-- Monotonicity of the faithful `p = 2ℓ+1` configuration curve on positive
natural numbers. -/
theorem sgPairCurve_antitone {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    sgPairCurve b ≤ sgPairCurve a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction k with
  | zero => simp
  | succ k ih =>
      rw [show a + (k + 1) = a + k + 1 by omega]
      have hstep0 := sgPairCurve_succ_lt (a + k) (by omega)
      exact (hstep0.le.trans ih)


/-- At the right endpoint `ℓ = 2q-1`, the faithful configuration curve still
exceeds the Step-1 threshold. -/
theorem sgPairCurve_endpoint_gt_threshold {q : ℕ} (h5 : 5 ≤ q) :
    ((q : ℚ) + 3) / (4 * q * (q + 2)) < sgPairCurve ((2 * q - 1 : ℕ) : ℚ) := by
  set x : ℚ := (q : ℚ) with hxdef
  have hx5 : (5 : ℚ) ≤ x := by
    rw [hxdef]
    exact_mod_cast h5
  have hxpos : 0 < x := by linarith
  have hcast : ((2 * q - 1 : ℕ) : ℚ) = 2 * x - 1 := by
    have hsucc : (2 * q - 1) + 1 = 2 * q := Nat.sub_add_cancel (by omega)
    have hcastsum : (((2 * q - 1) + 1 : ℕ) : ℚ) = (2 * q : ℕ) := by
      exact_mod_cast hsucc
    rw [hxdef]
    norm_num at hcastsum ⊢
    linarith
  rw [sgPairCurve, hcast]
  set y : ℚ := 2 * x - 1 with hydef
  have hypos : 0 < y := by rw [hydef]; linarith
  have hy9 : (9 : ℚ) ≤ y := by rw [hydef]; linarith
  have hApos : 0 < y ^ 2 - y + 1 := by nlinarith [sq_nonneg (y - 1)]
  have hUpos : 0 < 4 * y ^ 2 + 2 * y + 1 := by positivity
  have hdenpos : 0 < ((y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1)) *
      (4 * x * (x + 2)) := by positivity
  have hdiff : (2 * y ^ 3 + 3 * y ^ 2 + y + 1) /
        ((y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1)) -
      (x + 3) / (4 * x * (x + 2)) =
      (32 * x ^ 4 + 212 * x ^ 3 - 322 * x ^ 2 + 161 * x - 27) /
        (((y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1)) * (4 * x * (x + 2))) := by
    have hDyne : (y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1) ≠ 0 :=
      mul_ne_zero (ne_of_gt hApos) (ne_of_gt hUpos)
    have hTne : 4 * x * (x + 2) ≠ 0 := by positivity
    rw [div_sub_div _ _ hDyne hTne]
    congr 1
    rw [hydef]
    ring
  have hnumpos : 0 < 32 * x ^ 4 + 212 * x ^ 3 - 322 * x ^ 2 + 161 * x - 27 := by
    set t : ℚ := x - 5 with htdef
    have ht : 0 ≤ t := by rw [htdef]; linarith
    have hshift : 32 * x ^ 4 + 212 * x ^ 3 - 322 * x ^ 2 + 161 * x - 27 =
        32 * t ^ 4 + 852 * t ^ 3 + 7658 * t ^ 2 + 28841 * t + 39228 := by
      rw [htdef]
      ring
    rw [hshift]
    positivity
  have hfracpos : 0 < (2 * y ^ 3 + 3 * y ^ 2 + y + 1) /
        ((y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1)) -
      (x + 3) / (4 * x * (x + 2)) := by
    rw [hdiff]
    exact div_pos hnumpos hdenpos
  have htarget : (x + 3) / (4 * x * (x + 2)) <
      (2 * y ^ 3 + 3 * y ^ 2 + y + 1) /
        ((y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1)) := by linarith
  simpa [hxdef] using htarget


/-- Conversion of the divided Step-1 threshold comparison into the multiplied
form used by the v3 hypotheses. -/
lemma step1_mul_threshold_of_div_lt {q : ℕ} {c : ℚ} (hqpos : 0 < (q : ℚ))
    (h : ((q : ℚ) + 3) / (4 * q * (q + 2)) < c) :
    (q : ℚ) + 3 < 4 * q * (q + 2) * c := by
  have hdpos : 0 < 4 * (q : ℚ) * (q + 2) := by positivity
  have hmul : (q : ℚ) + 3 < c * (4 * q * (q + 2)) :=
    (div_lt_iff₀ hdpos).mp h
  nlinarith

/-- `SGCondition` supplies a configuration above the uniform Step-1 threshold;
since the maximum is at least that configuration value, the threshold
inequality holds for the maximum. -/
theorem step1_of_sgCondition {q : ℕ} (hq : q.Prime) (h5 : 5 ≤ q)
    (hcond : SGCondition q) {c : ℚ} (hc : IsConfigMax q c) :
    (q : ℚ) + 3 < 4 * q * (q + 2) * c := by
  have hqpos : 0 < (q : ℚ) := by exact_mod_cast hq.pos
  rcases hcond with hp2 | hp4 | hinterval
  · have hdvd : q ∣ (2 * q + 1) - 1 := by
      use 2
      omega
    have hconfval : IsGeneralQConfigurationValue q (qConfigValue q (2 * q + 1)) :=
      Or.inl ⟨2 * q + 1, hp2, hdvd, rfl⟩
    have hle : qConfigValue q (2 * q + 1) ≤ c := hc.2 _ hconfval
    have hqodd : q ≠ 2 := by omega
    have hcore : ((q : ℚ) + 3) / (q + 2) < 2 * q * qConfigValue q (2 * q + 1) := by
      have h := sg_step1_core hq hqodd hp2
      rwa [sgBound] at h
    have hle2 : 2 * (q : ℚ) * qConfigValue q (2 * q + 1) ≤ 2 * q * c := by
      exact mul_le_mul_of_nonneg_left hle (by positivity)
    have hbaselt : ((q : ℚ) + 3) / (q + 2) < 2 * q * c :=
      lt_of_lt_of_le hcore hle2
    have hq2pos : 0 < (q : ℚ) + 2 := by positivity
    have hscaled := mul_lt_mul_of_pos_right hbaselt hq2pos
    have hleft : ((q : ℚ) + 3) / (q + 2) * (q + 2) = q + 3 := by
      exact div_mul_cancel₀ _ (ne_of_gt hq2pos)
    rw [hleft] at hscaled
    have hcpos : 0 < c := configMax_pos hq hc
    have hfactorpos : 0 < (q : ℚ) * (q + 2) * c := by
      exact mul_pos (mul_pos hqpos hq2pos) hcpos
    nlinarith
  · have hdvd : q ∣ (4 * q + 1) - 1 := by
      use 4
      omega
    have hconfval : IsGeneralQConfigurationValue q (qConfigValue q (4 * q + 1)) :=
      Or.inl ⟨4 * q + 1, hp4, hdvd, rfl⟩
    have hle : qConfigValue q (4 * q + 1) ≤ c := hc.2 _ hconfval
    have hgt : ((q : ℚ) + 3) / (4 * q * (q + 2)) < qConfigValue q (4 * q + 1) :=
      qConfigValue_four_mul_add_one_gt_threshold hq h5 hp4
    exact step1_mul_threshold_of_div_lt hqpos (lt_of_lt_of_le hgt hle)
  · obtain ⟨ℓ, hℓprime, hqℓ, hℓlt, hp2ℓ⟩ := hinterval
    have hdvd : ℓ ∣ (2 * ℓ + 1) - 1 := by
      use 2
      omega
    have hconfval : IsGeneralQConfigurationValue q (sgConfigValue ℓ (2 * ℓ + 1)) :=
      Or.inr ⟨ℓ, 2 * ℓ + 1, hℓprime, hqℓ, hp2ℓ, hdvd, rfl⟩
    have hle : sgConfigValue ℓ (2 * ℓ + 1) ≤ c := hc.2 _ hconfval
    have hℓend : ℓ ≤ 2 * q - 1 := by omega
    have hanti : sgPairCurve ((2 * q - 1 : ℕ) : ℚ) ≤ sgPairCurve ℓ :=
      sgPairCurve_antitone (a := ℓ) (b := 2 * q - 1) hℓprime.pos hℓend
    have hend : ((q : ℚ) + 3) / (4 * q * (q + 2)) < sgPairCurve ((2 * q - 1 : ℕ) : ℚ) :=
      sgPairCurve_endpoint_gt_threshold h5
    have hcurve : ((q : ℚ) + 3) / (4 * q * (q + 2)) < sgPairCurve ℓ :=
      lt_of_lt_of_le hend hanti
    have hclosed : sgConfigValue ℓ (2 * ℓ + 1) = sgPairCurve ℓ :=
      sgConfigValue_two_mul_add_one_closed_form hℓprime hp2ℓ
    have hgt : ((q : ℚ) + 3) / (4 * q * (q + 2)) < sgConfigValue ℓ (2 * ℓ + 1) := by
      rwa [hclosed]
    exact step1_mul_threshold_of_div_lt hqpos (lt_of_lt_of_le hgt hle)

end PsiQ2
