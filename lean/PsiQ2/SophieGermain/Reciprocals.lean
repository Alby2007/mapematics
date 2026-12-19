import PsiQ2.SophieGermain.UpperBound
import Mathlib.Tactic

namespace PsiQ2

theorem piSG_le_add_one (x : ℕ) : piSG x ≤ x + 1 := by
  unfold piSG
  calc
    (((Finset.Icc 0 x).filter IsSophieGermain).card) ≤ (Finset.Icc 0 x).card :=
      Finset.card_filter_le _ _
    _ = x + 1 := by simp

theorem piSG_cast_le_two_mul {x : ℕ} (hx : 1 ≤ x) :
    (piSG x : ℝ) ≤ 2 * (x : ℝ) := by
  have hnat : piSG x ≤ 2 * x := by
    have h := piSG_le_add_one x
    omega
  exact_mod_cast hnat

private theorem two_mul_le_20000_ratio {x L : ℝ} (hx : 0 ≤ x) (hL : 0 < L)
    (hsq : L ^ 2 ≤ 9801) :
    2 * x ≤ 20000 * x / L ^ 2 := by
  have hQnonneg : 0 ≤ x / L ^ 2 := by positivity
  have halg : 2 * x = (2 * L ^ 2) * (x / L ^ 2) := by
    field_simp [ne_of_gt hL]
  rw [halg, mul_div_assoc]
  have hfac : 2 * L ^ 2 ≤ 20000 := by nlinarith
  exact mul_le_mul_of_nonneg_right hfac hQnonneg

/-- A uniform explicit form of the upper bound, valid down to `x = 2`.
For small `x` the crude density-zero factor is absorbed into the permissive
constant `20000`. -/
theorem piSG_le_20000_of_two_le {x : ℕ} (hx : 2 ≤ x) :
    (piSG x : ℝ) ≤ 20000 * x / (Real.log x) ^ 2 := by
  by_cases hlarge : 2 ^ 99 ≤ x
  · have hp := piSG_le_8000_of_two_pow99_le hlarge
    have hQnonneg : 0 ≤ (x : ℝ) / (Real.log x) ^ 2 := by positivity
    rw [mul_div_assoc] at hp ⊢
    exact hp.trans (mul_le_mul_of_nonneg_right (by norm_num : (8000 : ℝ) ≤ 20000) hQnonneg)
  · have hxlt : x < 2 ^ 99 := Nat.lt_of_not_ge hlarge
    have hcrude := piSG_cast_le_two_mul (x := x) (by omega)
    have hxpos : 0 < (x : ℝ) := by positivity
    have hxltreal : (x : ℝ) < ((2 ^ 99 : ℕ) : ℝ) := by exact_mod_cast hxlt
    have hlogltpow : Real.log x < Real.log (((2 ^ 99 : ℕ) : ℝ)) :=
      Real.log_lt_log hxpos hxltreal
    have hpowcast : ((2 ^ 99 : ℕ) : ℝ) = (2 : ℝ) ^ 99 := by norm_cast
    rw [hpowcast, Real.log_pow] at hlogltpow
    have h2le_exp : (2 : ℝ) ≤ Real.exp 1 := by
      have h := Real.add_one_le_exp (1 : ℝ)
      norm_num at h
      exact h
    have hlog2le1 : Real.log 2 ≤ 1 := by
      calc
        Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2le_exp
        _ = 1 := by simp
    have h99log2le : 99 * Real.log 2 ≤ (99 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hlog2le1 (by norm_num : (0 : ℝ) ≤ 99)
      simpa using hmul
    have hloglt99 : Real.log x < 99 := hlogltpow.trans_le h99log2le

    have hlognonneg : 0 ≤ Real.log x := by
      apply Real.log_nonneg
      have h2real : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
      linarith
    have hlogsq : (Real.log x) ^ 2 ≤ 9801 := by
      have h := pow_le_pow_left₀ hlognonneg hloglt99.le 2
      norm_num at h
      exact h
    have hlogpos : 0 < Real.log x := by
      apply Real.log_pos
      have h2real : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
      linarith
    have hsmall := two_mul_le_20000_ratio (x := (x : ℝ)) (L := Real.log x)
      hxpos.le hlogpos hlogsq
    exact hcrude.trans hsmall


theorem card_sg_log_fiber_le_piSG (u : Finset {p : ℕ // IsSophieGermain p}) (k : ℕ) :
    (u.filter (fun p => Nat.log 2 p.1 = k)).card ≤ piSG (2 ^ (k + 1)) := by
  classical
  let F : Finset {p : ℕ // IsSophieGermain p} :=
    u.filter (fun p => Nat.log 2 p.1 = k)
  let im : Finset ℕ := F.image Subtype.val
  have himcard : im.card = F.card := by
    dsimp [im]
    exact Finset.card_image_of_injective F Subtype.val_injective
  have hsubset : im ⊆ (Finset.Icc 0 (2 ^ (k + 1))).filter IsSophieGermain := by
    intro n hn
    dsimp [im] at hn
    rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
    have hpdata := Finset.mem_filter.mp hp
    have hlog : Nat.log 2 p.1 = k := hpdata.2
    have hpprime : p.1.Prime := p.2.1
    have hpne : p.1 ≠ 0 := hpprime.ne_zero
    have hupper : p.1 < 2 ^ (Nat.log 2 p.1).succ :=
      Nat.lt_pow_succ_log_self Nat.one_lt_two p.1
    rw [hlog] at hupper
    have hupperle : p.1 ≤ 2 ^ (k + 1) := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hupperle⟩, p.2⟩
  have hcardle : im.card ≤ ((Finset.Icc 0 (2 ^ (k + 1))).filter IsSophieGermain).card :=
    Finset.card_le_card hsubset
  unfold piSG
  change F.card ≤ ((Finset.Icc 0 (2 ^ (k + 1))).filter IsSophieGermain).card
  rw [← himcard]
  exact hcardle

theorem sg_inv_le_inv_two_pow_of_log_eq {p k : ℕ} (hp : p ≠ 0)
    (hlog : Nat.log 2 p = k) :
    (1 : ℝ) / p ≤ 1 / (2 ^ k : ℕ) := by
  have hlower : 2 ^ Nat.log 2 p ≤ p := Nat.pow_log_le_self 2 hp
  rw [hlog] at hlower
  have hlowerreal : ((2 ^ k : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hlower
  have hpowpos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  exact one_div_le_one_div_of_le hpowpos hlowerreal

private theorem sg_block_algebra_abstract {a c t : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) :
    (20000 * (2 * a) / (t * c) ^ 2) / a =
      (40000 / c ^ 2) / t ^ 2 := by
  field_simp [ha, hc]
  ring

theorem sg_block_algebra (k : ℕ) (hlog2 : Real.log 2 ≠ 0) :
    ((20000 * ((2 ^ (k + 1) : ℕ) : ℝ) /
        (Real.log (((2 ^ (k + 1) : ℕ) : ℝ))) ^ 2) / ((2 ^ k : ℕ) : ℝ)) =
      (40000 / (Real.log 2) ^ 2) / ((k : ℝ) + 1) ^ 2 := by
  have hXcast : ((2 ^ (k + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (k + 1) := by norm_cast
  have hdencast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by norm_cast
  have hpow2ne : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hkcast : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by norm_num
  rw [hXcast, hdencast, Real.log_pow, hkcast]
  have hpowsucc : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by
    rw [pow_succ]
    ring
  rw [hpowsucc]
  exact sg_block_algebra_abstract hpow2ne hlog2

/-- The constant in the uniform dyadic block estimate. -/
noncomputable def sgReciprocalBlockBound : ℝ :=
  40000 / (Real.log 2) ^ 2

theorem sg_log_fiber_sum_le (u : Finset {p : ℕ // IsSophieGermain p}) (k : ℕ) :
    (∑ p ∈ u.filter (fun p => Nat.log 2 p.1 = k), (1 : ℝ) / p.1) ≤
      sgReciprocalBlockBound / ((k : ℝ) + 1) ^ 2 := by
  classical
  let F : Finset {p : ℕ // IsSophieGermain p} :=
    u.filter (fun p => Nat.log 2 p.1 = k)
  have hsumconst :
      (∑ p ∈ F, (1 : ℝ) / p.1) ≤ (F.card : ℝ) / (2 ^ k : ℕ) := by
    calc
      (∑ p ∈ F, (1 : ℝ) / p.1) ≤ ∑ _p ∈ F, (1 : ℝ) / (2 ^ k : ℕ) := by
        apply Finset.sum_le_sum
        intro p hp
        have hlog : Nat.log 2 p.1 = k := (Finset.mem_filter.mp hp).2
        exact sg_inv_le_inv_two_pow_of_log_eq (p.2.1.ne_zero) hlog
      _ = (F.card : ℝ) / (2 ^ k : ℕ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
  have hcardnat : F.card ≤ piSG (2 ^ (k + 1)) := by
    change (u.filter (fun p => Nat.log 2 p.1 = k)).card ≤ piSG (2 ^ (k + 1))
    exact card_sg_log_fiber_le_piSG u k
  have hX2 : 2 ≤ 2 ^ (k + 1) := by
    have hpow : (2 : ℕ) ^ 1 ≤ 2 ^ (k + 1) :=
      Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ k + 1)
    simpa using hpow
  have hcardreal : (F.card : ℝ) ≤ (piSG (2 ^ (k + 1)) : ℝ) := by
    exact_mod_cast hcardnat
  have hpi := piSG_le_20000_of_two_le hX2
  have hnum : (F.card : ℝ) ≤
      20000 * ((2 ^ (k + 1) : ℕ) : ℝ) /
        (Real.log (((2 ^ (k + 1) : ℕ) : ℝ))) ^ 2 :=
    hcardreal.trans hpi
  have hinvnonneg : 0 ≤ (1 : ℝ) / ((2 ^ k : ℕ) : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hnum hinvnonneg
  have hdiv : (F.card : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤
      (20000 * ((2 ^ (k + 1) : ℕ) : ℝ) /
        (Real.log (((2 ^ (k + 1) : ℕ) : ℝ))) ^ 2) / ((2 ^ k : ℕ) : ℝ) := by
    simpa [div_eq_mul_inv, mul_assoc] using hmul
  have hlog2ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have halg := sg_block_algebra k hlog2ne
  unfold sgReciprocalBlockBound
  exact hsumconst.trans (hdiv.trans_eq halg)


theorem sum_inv_succ_sq_le_two_sub_inv (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Finset.range n, (1 : ℝ) / (k + 1) ^ 2) ≤ 2 - (1 : ℝ) / n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      rw [Finset.sum_range_succ]
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
      have hstep : (1 : ℝ) / (n + 1) ^ 2 ≤ 1 / n - 1 / (n + 1) := by
        have hdiffeq : (1 : ℝ) / n - 1 / (n + 1) =
            1 / ((n : ℝ) * (n + 1)) := by
          field_simp [ne_of_gt hnpos]
          ring
        have hsq : (n : ℝ) * (n + 1) ≤ (n + 1) ^ 2 := by
          nlinarith
        have hleftpos : (0 : ℝ) < (n : ℝ) * (n + 1) := by positivity
        have hinv : (1 : ℝ) / (n + 1) ^ 2 ≤ 1 / ((n : ℝ) * (n + 1)) := by
          exact one_div_le_one_div_of_le hleftpos hsq
        rwa [hdiffeq]
      have htarget : (2 - (1 : ℝ) / n) + (1 : ℝ) / (n + 1) ^ 2 ≤
          2 - (1 : ℝ) / ((n : ℝ) + 1) := by
        nlinarith
      calc
        (∑ k ∈ Finset.range n, (1 : ℝ) / (k + 1) ^ 2) + (1 : ℝ) / (↑n + 1) ^ 2
            ≤ (2 - (1 : ℝ) / n) + (1 : ℝ) / (n + 1) ^ 2 := by
              nlinarith
        _ ≤ 2 - (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
          simpa [Nat.cast_add, Nat.cast_one] using htarget

theorem sum_inv_succ_sq_le_two (n : ℕ) :
    (∑ k ∈ Finset.range n, (1 : ℝ) / (k + 1) ^ 2) ≤ 2 := by
  by_cases hn : 1 ≤ n
  · have hinvnonneg : 0 ≤ (1 : ℝ) / (n : ℝ) := by positivity
    exact (sum_inv_succ_sq_le_two_sub_inv n hn).trans (by linarith)
  · interval_cases n
    norm_num

/-- Brun's convergence theorem for Sophie Germain primes, obtained here from
the explicit Selberg upper bound by dyadic decomposition. -/
theorem summable_inv_sophieGermain :
    Summable (fun p : {p : ℕ // IsSophieGermain p} => (1 : ℝ) / p) := by
  classical
  refine summable_of_sum_le (c := 2 * sgReciprocalBlockBound) ?_ ?_
  · intro p
    positivity
  · intro u
    let cfun : {p : ℕ // IsSophieGermain p} → ℕ := fun p => Nat.log 2 p.1
    let K : ℕ := u.sup cfun
    have hmap : ∀ p ∈ u, cfun p ∈ Finset.range (K + 1) := by
      intro p hp
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hp))
    have hfib := Finset.sum_fiberwise_of_maps_to hmap
      (fun p : {p : ℕ // IsSophieGermain p} => (1 : ℝ) / p.1)
    rw [← hfib]
    have hB : 0 ≤ sgReciprocalBlockBound := by
      unfold sgReciprocalBlockBound
      positivity
    calc
      (∑ k ∈ Finset.range (K + 1),
          ∑ p ∈ u.filter (fun p => cfun p = k), (1 : ℝ) / p.1)
          ≤ ∑ k ∈ Finset.range (K + 1),
            sgReciprocalBlockBound / ((k : ℝ) + 1) ^ 2 := by
            apply Finset.sum_le_sum
            intro k hk
            change (∑ p ∈ u.filter (fun p => Nat.log 2 p.1 = k), (1 : ℝ) / p.1) ≤
              sgReciprocalBlockBound / ((k : ℝ) + 1) ^ 2
            exact sg_log_fiber_sum_le u k
      _ = sgReciprocalBlockBound *
            ∑ k ∈ Finset.range (K + 1), (1 : ℝ) / (k + 1) ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          field_simp
      _ ≤ sgReciprocalBlockBound * 2 :=
        mul_le_mul_of_nonneg_left (sum_inv_succ_sq_le_two (K + 1)) hB
      _ = 2 * sgReciprocalBlockBound := by ring

end PsiQ2
