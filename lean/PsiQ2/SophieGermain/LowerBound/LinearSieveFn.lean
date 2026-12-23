import PsiQ2.SophieGermain.LowerBound.RosserWeights
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The linear sieve, part 2: the functions `f_n`, their support and their decay (Brief 78)

**Unconditional file.** This is Stage B of the proof of `linearSieve_obligation`
(blueprint §34.2 of `docs/sg_character_large_sieve.md`, nodes B1–B6; the check against
the source is §35.1). Everything here is about explicit real functions. No obligation
changes status, and the linear sieve is not yet proved.

The source is Bordignon–Johnston–Starichkova, arXiv 2207.09452 ([BJS]), §2:
* `h`, (7), PDF p. 5;
* the `f_n`, (15)–(17), PDF p. 6;
* the bounds, Lemmas 8–10, PDF pp. 7–9.

Contents:
* `hfn` is `h`, and `Hfn s = ∫_s^∞ h(t − 1) dt` is `H`.
* `hfn_sub_one_le` is B4: `h(s − 1) ⩽ (4e/3)·h(s)` for `s ⩾ 2`.
* `Hfn_le` is B5: `H(s) ⩽ κ·s·h(s)` for `s ⩾ 2`, with `κ = 9607/10000`. Its companion
  `Hfn_three_le` is `H(3) ⩽ κ̃·s·h(s)` on `[1, 3]`, with `κ̃ = 9214/10000`. The tight
  case is `s = 2`, with slack `4.6·10⁻⁶`. It rests on `Etail_le`, an upper bound for
  `E₁(3) = ∫_3^∞ e^{−u}/u du`: Taylor pieces of degree 8 on `[3, 11]`, moments
  `∫_0^1 u^k e^{−u} du` computed exactly, a tail bound beyond `11`, and
  `e^{−1} ∈ [0.36787944, 0.36787945]` from mathlib's nine-digit bounds for `e`.
* `fn n` is `f_n`, by recursion: `f_1(s) = max(3 − s, 0)/s`, and for `n ⩾ 2`,
  `f_n(s) = s⁻¹ ∫_{max(s, c_n)}^{n+2} f_{n−1}(t − 1) dt`. Here `c_n = 3` for odd `n` and
  `2` for even `n`.
* B3 and the other properties of `f_n`, and B6 (the decay `f_n ⩽ 2e²κ^{n−1}h`), with
  the summability corollaries.
-/

namespace PsiQ2

open Real MeasureTheory Set intervalIntegral

namespace LinearSieveFn

/-! ### `h` -/

/-- `h(s)` of [BJS] (7): `e^{−2}` on `[1, 2]`, `e^{−s}` on `[2, 3]`, `3s⁻¹e^{−s}` for
`s ⩾ 3`. As a single closed form, `e^{−max(s,2)}·3/max(s,3)`, which is `e^{−2}` for every
`s ⩽ 2`. -/
noncomputable def hfn (s : ℝ) : ℝ := exp (-max s 2) * (3 / max s 3)

theorem hfn_of_le_two {s : ℝ} (hs : s ≤ 2) : hfn s = exp (-2) := by
  unfold hfn
  rw [max_eq_right hs, max_eq_right (by linarith)]; norm_num

theorem hfn_of_mem {s : ℝ} (h2 : 2 ≤ s) (h3 : s ≤ 3) : hfn s = exp (-s) := by
  unfold hfn
  rw [max_eq_left h2, max_eq_right h3]; norm_num

theorem hfn_of_ge {s : ℝ} (h3 : 3 ≤ s) : hfn s = 3 * exp (-s) / s := by
  unfold hfn
  rw [max_eq_left (by linarith : (2 : ℝ) ≤ s), max_eq_left h3]; ring

theorem hfn_continuous : Continuous hfn := by
  unfold hfn
  refine (continuous_exp.comp (continuous_id.max continuous_const).neg).mul
    (continuous_const.div (continuous_id.max continuous_const) fun s => ?_)
  exact (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) (le_max_right s 3)).ne'

theorem hfn_pos (s : ℝ) : 0 < hfn s := by
  unfold hfn
  exact mul_pos (exp_pos _) (div_pos (by norm_num)
    (lt_of_lt_of_le (by norm_num) (le_max_right s 3)))

theorem hfn_le_exp_neg (s : ℝ) : hfn s ≤ exp (-s) := by
  unfold hfn
  have h1 : exp (-max s 2) ≤ exp (-s) := exp_le_exp.mpr (by linarith [le_max_left s 2])
  have h2 : 3 / max s 3 ≤ 1 := by
    rw [div_le_one (lt_of_lt_of_le (by norm_num) (le_max_right s 3))]; exact le_max_right s 3
  have h3 : 0 ≤ 3 / max s 3 := div_nonneg (by norm_num) (le_trans (by norm_num) (le_max_right s 3))
  calc exp (-max s 2) * (3 / max s 3) ≤ exp (-s) * 1 :=
        mul_le_mul h1 h2 h3 (exp_pos _).le
    _ = exp (-s) := mul_one _

/-! ### Enclosures of `e` -/

theorem exp_one_le_three : exp 1 ≤ 3 := by
  have := Real.exp_one_lt_d9; linarith

theorem exp_one_le_kappa_mul_three : exp 1 ≤ 3 * (9607 / 10000) := by
  have := Real.exp_one_lt_d9; linarith

/-! ### B4 -/

/-- **B4** ([BJS] Lemma 9, the `γ₃ = 4e/3` part, extended to all `s ⩾ 2`):
`h(s − 1) ⩽ (4e/3)·h(s)`. -/
theorem hfn_sub_one_le {s : ℝ} (hs : 2 ≤ s) : hfn (s - 1) ≤ 4 * exp 1 / 3 * hfn s := by
  have he := exp_pos 1
  rcases le_total s 3 with h3 | h3
  · rw [hfn_of_le_two (by linarith), hfn_of_mem hs h3]
    have : exp (-2) = exp (s - 2) * exp (-s) := by rw [← exp_add]; ring_nf
    rw [this]
    have hle : exp (s - 2) ≤ exp 1 := exp_le_exp.mpr (by linarith)
    have := exp_pos (-s)
    nlinarith
  · rcases le_total s 4 with h4 | h4
    · rw [hfn_of_mem (by linarith) (by linarith), hfn_of_ge h3]
      have : exp (-(s - 1)) = exp 1 * exp (-s) := by rw [← exp_add]; ring_nf
      rw [this]
      have hs0 : 0 < s := by linarith
      have := exp_pos (-s)
      rw [show 4 * exp 1 / 3 * (3 * exp (-s) / s) = 4 * (exp 1 * exp (-s)) / s by ring,
        le_div_iff₀ hs0]
      nlinarith [mul_pos he this]
    · rw [hfn_of_ge (by linarith), hfn_of_ge h3]
      have : exp (-(s - 1)) = exp 1 * exp (-s) := by rw [← exp_add]; ring_nf
      rw [this]
      have hs1 : 0 < s - 1 := by linarith
      have hs0 : 0 < s := by linarith
      have hp := mul_pos he (exp_pos (-s))
      rw [div_le_iff₀ hs1, show 4 * exp 1 / 3 * (3 * exp (-s) / s) * (s - 1) =
        4 * (exp 1 * exp (-s)) * (s - 1) / s by ring, le_div_iff₀ hs0]
      nlinarith

/-! ### `H` and `E₁(3)` -/

theorem hfn_nonneg (s : ℝ) : 0 ≤ hfn s := (hfn_pos s).le

theorem integrableOn_hfn (c : ℝ) : IntegrableOn hfn (Ioi c) := by
  refine Integrable.mono' (integrableOn_exp_neg_Ioi c) hfn_continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (hfn_pos x)]
  exact hfn_le_exp_neg x

/-- `H(s) = ∫_s^∞ h(t − 1) dt` of [BJS] Lemma 10, written after the substitution
`u = t − 1` as `∫_{s−1}^∞ h(u) du`. -/
noncomputable def Hfn (s : ℝ) : ℝ := ∫ u in Ioi (s - 1), hfn u

/-- `E = E₁(3) = ∫_3^∞ e^{−u}/u du`, the one improper integral of Stage B. -/
noncomputable def Etail : ℝ := ∫ u in Ioi (3 : ℝ), exp (-u) / u

theorem integrableOn_exp_neg_div (c : ℝ) (hc : 1 ≤ c) :
    IntegrableOn (fun u => exp (-u) / u) (Ioi c) := by
  refine Integrable.mono' (integrableOn_exp_neg_Ioi c)
    ((continuous_exp.comp continuous_neg).measurable.div measurable_id).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
  have hu1 : 1 ≤ u := le_trans hc (le_of_lt hu)
  have hu0 : 0 < u := by linarith
  rw [Real.norm_eq_abs, abs_of_pos (div_pos (exp_pos _) hu0), div_le_iff₀ hu0]
  nlinarith [exp_pos (-u)]

theorem Hfn_le_exp (s : ℝ) : Hfn s ≤ exp (-(s - 1)) := by
  unfold Hfn
  rw [← integral_exp_neg_Ioi]
  exact setIntegral_mono (integrableOn_hfn _) (integrableOn_exp_neg_Ioi _) hfn_le_exp_neg

theorem Hfn_nonneg (s : ℝ) : 0 ≤ Hfn s :=
  setIntegral_nonneg measurableSet_Ioi fun u _ => hfn_nonneg u

theorem integral_exp_neg_interval (a b : ℝ) : ∫ u in a..b, exp (-u) = exp (-a) - exp (-b) := by
  rw [intervalIntegral.integral_comp_neg (fun u => exp u), integral_exp]

/-- The closed form of `H` for `s ⩽ 3`: `H(s) = (3 − s)e^{−2} + (e^{−2} − e^{−3}) + 3E`. -/
theorem Hfn_eq_of_le_three {s : ℝ} (hs : s ≤ 3) :
    Hfn s = (3 - s) * exp (-2) + (exp (-2) - exp (-3)) + 3 * Etail := by
  unfold Hfn
  rw [← intervalIntegral.integral_interval_add_Ioi (integrableOn_hfn (s - 1))
      (integrableOn_hfn 2),
    ← intervalIntegral.integral_interval_add_Ioi (integrableOn_hfn 2) (integrableOn_hfn 3)]
  have h1 : ∫ u in (s - 1)..2, hfn u = (3 - s) * exp (-2) := by
    rw [intervalIntegral.integral_congr (g := fun _ => exp (-2)) fun u hu => ?_]
    · rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    · have : u ≤ 2 := by
        rcases le_total (s - 1) 2 with h | h
        · rw [uIcc_of_le h] at hu; exact hu.2
        · rw [uIcc_of_ge h] at hu; linarith [hu.2]
      exact hfn_of_le_two this
  have h2 : ∫ u in (2 : ℝ)..3, hfn u = exp (-2) - exp (-3) := by
    rw [intervalIntegral.integral_congr (g := fun u => exp (-u)) fun u hu => ?_]
    · exact integral_exp_neg_interval 2 3
    · rw [uIcc_of_le (by norm_num)] at hu
      exact hfn_of_mem hu.1 hu.2
  have h3 : ∫ u in Ioi (3 : ℝ), hfn u = 3 * Etail := by
    unfold Etail
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    rw [hfn_of_ge (le_of_lt hu)]; ring
  rw [h1, h2, h3]; ring

/-! ### The moments `∫_0^1 x^k e^{−x} dx` -/

/-- `mom k = ∫_0^1 x^k e^{−x} dx`. -/
noncomputable def mom (k : ℕ) : ℝ := ∫ x in (0 : ℝ)..1, x ^ k * exp (-x)

theorem mom_zero : mom 0 = 1 - exp (-1) := by
  unfold mom
  simp only [pow_zero, one_mul]
  rw [integral_exp_neg_interval]; simp

theorem mom_succ (k : ℕ) : mom (k + 1) = (k + 1) * mom k - exp (-1) := by
  unfold mom
  have hu : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => x ^ (k + 1))
      ((k + 1 : ℝ) * x ^ k) x := fun x _ => by
    simpa using hasDerivAt_pow (k + 1) x
  have hv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => -exp (-x)) (exp (-x)) x :=
    fun x _ => by
      have := ((hasDerivAt_neg x).exp).neg
      convert this using 1; ring
  have hint1 : IntervalIntegrable (fun x : ℝ => (k + 1 : ℝ) * x ^ k) volume 0 1 :=
    (continuous_const.mul (continuous_pow k)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun x : ℝ => exp (-x)) volume 0 1 :=
    (continuous_exp.comp continuous_neg).intervalIntegrable _ _
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hint1 hint2]
  have : ∫ x in (0 : ℝ)..1, (k + 1 : ℝ) * x ^ k * -exp (-x) =
      -((k + 1 : ℝ) * ∫ x in (0 : ℝ)..1, x ^ k * exp (-x)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    congr 1; funext x; ring
  rw [this]; simp; ring

/-- The shifted moment: `∫_a^{a+1} (u − a)^k e^{−u} du = e^{−a}·mom k`. -/
theorem integral_shift_mom (a : ℝ) (k : ℕ) :
    ∫ u in a..(a + 1), (u - a) ^ k * exp (-u) = exp (-a) * mom k := by
  have : (fun u : ℝ => (u - a) ^ k * exp (-u)) =
      fun u => (fun v : ℝ => exp (-a) * (v ^ k * exp (-v))) (u - a) := by
    funext u
    have : exp (-u) = exp (-a) * exp (-(u - a)) := by rw [← exp_add]; ring_nf
    rw [this]; ring
  rw [this, intervalIntegral.integral_comp_sub_right (fun v : ℝ => exp (-a) * (v ^ k * exp (-v))),
    intervalIntegral.integral_const_mul]
  unfold mom
  simp

/-! ### The Taylor pieces -/

/-- The alternating Taylor polynomial of `1/u` at `a`, of degree `8`. -/
noncomputable def taylorInv (a u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 9, (-1) ^ k / a ^ (k + 1) * (u - a) ^ k

theorem taylorInv_mul (a u : ℝ) (ha : 0 < a) :
    taylorInv a u * u = 1 + ((u - a) / a) ^ 9 := by
  unfold taylorInv
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  field_simp
  ring

theorem inv_le_taylorInv {a u : ℝ} (ha : 0 < a) (hu : a ≤ u) : 1 / u ≤ taylorInv a u := by
  have hu0 : 0 < u := by linarith
  have hx : 0 ≤ ((u - a) / a) ^ 9 := pow_nonneg (div_nonneg (by linarith) ha.le) 9
  rw [div_le_iff₀ hu0, taylorInv_mul a u ha]
  linarith

/-- One piece: `∫_a^{a+1} e^{−u}/u du ⩽ e^{−a} Σ_{k⩽8} (−1)^k mom k / a^{k+1}`. -/
theorem piece_le (a : ℝ) (ha : 1 ≤ a) :
    ∫ u in a..(a + 1), exp (-u) / u ≤
      exp (-a) * ∑ k ∈ Finset.range 9, (-1) ^ k / a ^ (k + 1) * mom k := by
  have ha0 : 0 < a := by linarith
  have hcont : ContinuousOn (fun u : ℝ => exp (-u) / u) (uIcc a (a + 1)) := by
    refine ((continuous_exp.comp continuous_neg).continuousOn).div continuousOn_id fun u hu => ?_
    rw [uIcc_of_le (by linarith)] at hu
    exact (lt_of_lt_of_le ha0 hu.1).ne'
  have hg : Continuous (fun u : ℝ => exp (-u) * taylorInv a u) := by
    unfold taylorInv
    fun_prop
  calc ∫ u in a..(a + 1), exp (-u) / u
      ≤ ∫ u in a..(a + 1), exp (-u) * taylorInv a u := by
        refine intervalIntegral.integral_mono_on (by linarith) (hcont.intervalIntegrable)
          (hg.intervalIntegrable _ _) fun u hu => ?_
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (inv_le_taylorInv ha0 hu.1) (exp_pos _).le
    _ = ∑ k ∈ Finset.range 9, (-1) ^ k / a ^ (k + 1) * ∫ u in a..(a + 1), (u - a) ^ k * exp (-u) := by
        unfold taylorInv
        simp_rw [Finset.mul_sum]
        rw [intervalIntegral.integral_finsetSum
          (f := fun k u => exp (-u) * ((-1) ^ k / a ^ (k + 1) * (u - a) ^ k))
          fun k _ => (by fun_prop : Continuous fun u : ℝ =>
            exp (-u) * ((-1) ^ k / a ^ (k + 1) * (u - a) ^ k)).intervalIntegrable _ _]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← intervalIntegral.integral_const_mul]
        congr 1; funext u; ring
    _ = exp (-a) * ∑ k ∈ Finset.range 9, (-1) ^ k / a ^ (k + 1) * mom k := by
        simp_rw [integral_shift_mom, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring

theorem tail_le : ∫ u in Ioi (11 : ℝ), exp (-u) / u ≤ exp (-11) / 11 := by
  have : ∫ u in Ioi (11 : ℝ), exp (-u) / u ≤ ∫ u in Ioi (11 : ℝ), exp (-u) / 11 := by
    refine setIntegral_mono_on (integrableOn_exp_neg_div 11 (by norm_num))
      ((integrableOn_exp_neg_Ioi 11).div_const 11) measurableSet_Ioi fun u hu => ?_
    exact div_le_div_of_nonneg_left (exp_pos _).le (by norm_num) (le_of_lt hu)
  refine this.trans (le_of_eq ?_)
  rw [MeasureTheory.integral_div, integral_exp_neg_Ioi]

/-! ### The bound for `E₁(3)` -/

theorem intervalIntegrable_exp_neg_div {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun u : ℝ => exp (-u) / u) volume a b := by
  refine ContinuousOn.intervalIntegrable
    (((continuous_exp.comp continuous_neg).continuousOn).div continuousOn_id fun u hu => ?_)
  rw [uIcc_of_le hab] at hu
  exact (lt_of_lt_of_le (by linarith) hu.1).ne'

/-- `E ⩽ Σ_{i<8} e^{−(3+i)} Σ_{k⩽8} (−1)^k mom k/(3+i)^{k+1} + e^{−11}/11`. -/
theorem Etail_le_sum :
    Etail ≤ ∑ i ∈ Finset.range 8, exp (-((3 : ℝ) + i)) *
        ∑ k ∈ Finset.range 9, (-1) ^ k / ((3 : ℝ) + i) ^ (k + 1) * mom k +
      exp (-11) / 11 := by
  unfold Etail
  rw [← intervalIntegral.integral_interval_add_Ioi (integrableOn_exp_neg_div 3 (by norm_num))
    (integrableOn_exp_neg_div 11 (by norm_num))]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun u : ℝ => exp (-u) / u) (μ := volume) (a := fun k : ℕ => (3 : ℝ) + k) (n := 8)
    fun k _ => intervalIntegrable_exp_neg_div
      (by have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith) (by push_cast; linarith)
  norm_num at hsum
  rw [← hsum]
  refine add_le_add (Finset.sum_le_sum fun i _ => ?_) tail_le
  have h := piece_le ((3 : ℝ) + i) (by have : (0 : ℝ) ≤ i := i.cast_nonneg; linarith)
  rw [add_assoc] at h
  exact h

/-- The moments as polynomials in `t = e^{−1}`: `mom k = momPoly k (e^{−1})`. -/
noncomputable def momPoly : ℕ → ℝ → ℝ
  | 0, t => 1 - t
  | k + 1, t => (k + 1) * momPoly k t - t

theorem mom_eq_momPoly (k : ℕ) : mom k = momPoly k (exp (-1)) := by
  induction k with
  | zero => rw [mom_zero]; rfl
  | succ k ih => rw [mom_succ, ih]; rfl

theorem exp_neg_natCast (n : ℕ) : exp (-(n : ℝ)) = exp (-1) ^ n := by
  rw [← Real.exp_nat_mul]; ring_nf

/-- The numerical core: a polynomial inequality in `t` on the enclosure of `e^{−1}`. -/
theorem Etail_poly_le (t : ℝ) (h1 : 0.36787944 ≤ t) (h2 : t ≤ 0.36787945) :
    3 * (∑ i ∈ Finset.range 8, t ^ (3 + i) *
        ∑ k ∈ Finset.range 9, (-1) ^ k / (((3 + i : ℕ)) : ℝ) ^ (k + 1) * momPoly k t +
      t ^ 11 / 11) ≤ t ^ 3 - 2 * (1 - 9607 / 10000) * t ^ 2 := by
  have b : ∀ d : ℕ, (0.36787944 : ℝ) ^ d ≤ t ^ d ∧ t ^ d ≤ (0.36787945 : ℝ) ^ d := fun d =>
    ⟨pow_le_pow_left₀ (by norm_num) h1 d, pow_le_pow_left₀ (by linarith) h2 d⟩
  obtain ⟨l2, u2⟩ := b 2; obtain ⟨l3, u3⟩ := b 3; obtain ⟨l4, u4⟩ := b 4
  obtain ⟨l5, u5⟩ := b 5; obtain ⟨l6, u6⟩ := b 6; obtain ⟨l7, u7⟩ := b 7
  obtain ⟨l8, u8⟩ := b 8; obtain ⟨l9, u9⟩ := b 9; obtain ⟨l10, u10⟩ := b 10
  obtain ⟨l11, u11⟩ := b 11; obtain ⟨l12, u12⟩ := b 12
  norm_num at l2 u2 l3 u3 l4 u4 l5 u5 l6 u6 l7 u7 l8 u8 l9 u9 l10 u10 l11 u11 l12 u12
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, momPoly]
  norm_num
  ring_nf
  linarith

theorem exp_neg_one_mem : (0.36787944 : ℝ) ≤ exp (-1) ∧ exp (-1) ≤ 0.36787945 := by
  have h : exp (-1) * exp 1 = 1 := by rw [← exp_add]; simp
  have hl := Real.exp_one_lt_d9
  have hu := Real.exp_one_gt_d9
  have hp := exp_pos (-1)
  constructor <;> nlinarith

/-- **The tight step**: `3E ⩽ e^{−3} − 2(1 − κ)e^{−2}`, with `κ = 9607/10000`. -/
theorem three_Etail_le : 3 * Etail ≤ exp (-3) - 2 * (1 - 9607 / 10000) * exp (-2) := by
  set t := exp (-1) with ht
  have hsum : (∑ i ∈ Finset.range 8, exp (-((3 : ℝ) + i)) *
        ∑ k ∈ Finset.range 9, (-1) ^ k / ((3 : ℝ) + i) ^ (k + 1) * mom k + exp (-11) / 11) =
      ∑ i ∈ Finset.range 8, t ^ (3 + i) *
        ∑ k ∈ Finset.range 9, (-1) ^ k / (((3 + i : ℕ)) : ℝ) ^ (k + 1) * momPoly k t +
      t ^ 11 / 11 := by
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : exp (-((3 : ℝ) + i)) = t ^ (3 + i) := by
        rw [ht, ← exp_neg_natCast]; push_cast; ring_nf
      rw [h1]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mom_eq_momPoly]; push_cast; ring
    · rw [ht, ← exp_neg_natCast]; norm_num
  have h3 : exp (-3) = t ^ 3 := by rw [ht, ← exp_neg_natCast]; norm_num
  have h2 : exp (-2) = t ^ 2 := by rw [ht, ← exp_neg_natCast]; norm_num
  have key := Etail_poly_le t exp_neg_one_mem.1 exp_neg_one_mem.2
  rw [← hsum] at key
  rw [h3, h2]
  linarith [Etail_le_sum]

/-- The tangent line of `s ↦ se^{−s}` at `2`: `(4 − s)e^{−2} ⩽ se^{−s}` on `[2, 3]`. -/
theorem tangent_le {s : ℝ} (h2 : 2 ≤ s) (h3 : s ≤ 3) : (4 - s) * exp (-2) ≤ s * exp (-s) := by
  set u := s - 2 with hu
  have hu0 : 0 ≤ u := by linarith
  have hu1 : u ≤ 1 := by linarith
  have hb := Real.exp_bound' hu0 hu1 (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
  norm_num at hb
  have hsplit : exp (-2) = exp (-s) * exp u := by rw [← exp_add, hu]; ring_nf
  rw [hsplit]
  have hes := exp_pos (-s)
  have hpoly : (2 - u) * exp u ≤ 2 + u := by
    have h := mul_le_mul_of_nonneg_left hb (by linarith : (0 : ℝ) ≤ 2 - u)
    nlinarith [pow_nonneg hu0 3, pow_nonneg hu0 4]
  have : (4 - s) * (exp (-s) * exp u) = exp (-s) * ((2 - u) * exp u) := by rw [hu]; ring
  rw [this, show s * exp (-s) = exp (-s) * (2 + u) by rw [hu]; ring]
  exact mul_le_mul_of_nonneg_left hpoly hes.le

/-- **B5** ([BJS] Lemma 10, `κ₂ = 0.9607`): `H(s) ⩽ κ·s·h(s)` for `s ⩾ 2`. -/
theorem Hfn_le {s : ℝ} (hs : 2 ≤ s) : Hfn s ≤ 9607 / 10000 * s * hfn s := by
  rcases le_total s 3 with h3 | h3
  · rw [Hfn_eq_of_le_three h3, hfn_of_mem hs h3]
    have ht := tangent_le hs h3
    have hE := three_Etail_le
    have he2 := exp_pos (-2)
    nlinarith
  · have hle := Hfn_le_exp s
    rw [hfn_of_ge h3]
    have hs0 : 0 < s := by linarith
    have : exp (-(s - 1)) = exp 1 * exp (-s) := by rw [← exp_add]; ring_nf
    rw [this] at hle
    have : 9607 / 10000 * s * (3 * exp (-s) / s) = 3 * (9607 / 10000) * exp (-s) := by
      field_simp
    rw [this]
    have := exp_one_le_kappa_mul_three
    nlinarith [exp_pos (-s)]

/-- `H(3) = H(2) − e^{−2}`. -/
theorem Hfn_three_eq : Hfn 3 = Hfn 2 - exp (-2) := by
  rw [Hfn_eq_of_le_three le_rfl, Hfn_eq_of_le_three (by norm_num)]; ring

theorem exp_neg_two_le_mul_hfn {s : ℝ} (h1 : 1 ≤ s) (h3 : s ≤ 3) : exp (-2) ≤ s * hfn s := by
  rcases le_total s 2 with h2 | h2
  · rw [hfn_of_le_two h2]; nlinarith [exp_pos (-2)]
  · rw [hfn_of_mem h2 h3]
    have := tangent_le h2 h3
    nlinarith [exp_pos (-2)]

/-- **(26)** of [BJS] Lemma 10 (`κ̃ = 0.9214`): `H(3) ⩽ κ̃·s·h(s)` for `1 ⩽ s ⩽ 3`. -/
theorem Hfn_three_le {s : ℝ} (h1 : 1 ≤ s) (h3 : s ≤ 3) : Hfn 3 ≤ 9214 / 10000 * s * hfn s := by
  have h2 := Hfn_le (le_refl (2 : ℝ))
  rw [hfn_of_mem le_rfl (by norm_num)] at h2
  rw [Hfn_three_eq]
  have := exp_neg_two_le_mul_hfn h1 h3
  have he := exp_pos (-2)
  nlinarith

/-! ### The functions `f_n` -/

/-- The lower limit `c_n` of (16)–(17): `3` for odd `n`, `2` for even `n`. -/
noncomputable def cLow (n : ℕ) : ℝ := if n % 2 = 1 then 3 else 2

theorem two_le_cLow (n : ℕ) : 2 ≤ cLow n := by
  unfold cLow; split_ifs <;> norm_num

/-- The functions `f_n` of [BJS] (15)–(17). `f_1(s) = max(3 − s, 0)/s`, and for `n ⩾ 2`,
`f_n(s) = s⁻¹ ∫_{max(s, c_n)}^{n+2} f_{n−1}(t − 1) dt`. The upper limit `n + 2` loses
nothing, by the support (`fn_eq_zero`); `fn_recursion` gives the form with `∫^∞`. -/
noncomputable def fn : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, s => max (3 - s) 0 / s
  | n + 2, s => (∫ t in (max s (cLow (n + 2)))..((n : ℝ) + 4), fn (n + 1) (t - 1)) / s

theorem fn_two_add (n : ℕ) (s : ℝ) :
    fn (n + 2) s = (∫ t in (max s (cLow (n + 2)))..((n : ℝ) + 4), fn (n + 1) (t - 1)) / s :=
  rfl

/-- The four properties carried by the induction: support (B3), nonnegativity, continuity
and monotonicity, the last three on `(0, ∞)`. -/
def FnGood (n : ℕ) : Prop :=
  (∀ s : ℝ, (n : ℝ) + 2 ≤ s → fn n s = 0) ∧ (∀ s : ℝ, 0 < s → 0 ≤ fn n s) ∧
    ContinuousOn (fn n) (Ioi 0) ∧ AntitoneOn (fn n) (Ioi 0)

theorem fnGood_one : FnGood 1 := by
  refine ⟨fun s hs => ?_, fun s hs => ?_, ?_, ?_⟩
  · show max (3 - s) 0 / s = 0
    norm_num at hs
    rw [max_eq_right (by linarith)]; simp
  · exact div_nonneg (le_max_right _ _) hs.le
  · show ContinuousOn (fun s : ℝ => max (3 - s) 0 / s) (Ioi 0)
    exact ((continuous_const.sub continuous_id).max continuous_const).continuousOn.div
      continuousOn_id fun s hs => (ne_of_gt hs)
  · intro s hs s' hs' hss'
    show max (3 - s') 0 / s' ≤ max (3 - s) 0 / s
    have h1 : max (3 - s') 0 ≤ max (3 - s) 0 := max_le_max (by linarith) le_rfl
    calc max (3 - s') 0 / s' ≤ max (3 - s) 0 / s' :=
          div_le_div_of_nonneg_right h1 (le_of_lt hs')
      _ ≤ max (3 - s) 0 / s :=
          div_le_div_of_nonneg_left (le_max_right _ _) hs hss'

section Step

variable (n : ℕ)

/-- The clamped integrand `g(t) = f_{n+1}(max(t, 2) − 1)`, which agrees with
`f_{n+1}(t − 1)` for `t ⩾ 2`. -/
noncomputable def gClamp (t : ℝ) : ℝ := fn (n + 1) (max t 2 - 1)

/-- `J(x) = ∫_x^{n+4} g`. -/
noncomputable def Jfn (x : ℝ) : ℝ := ∫ t in x..((n : ℝ) + 4), gClamp n t

variable {n}

theorem max_sub_one_pos (t : ℝ) : 0 < max t 2 - 1 := by
  have := le_max_right t 2; linarith

theorem gClamp_continuous (h : FnGood (n + 1)) : Continuous (gClamp n) :=
  h.2.2.1.comp_continuous ((continuous_id.max continuous_const).sub continuous_const)
    fun t => max_sub_one_pos t

theorem gClamp_nonneg (h : FnGood (n + 1)) (t : ℝ) : 0 ≤ gClamp n t :=
  h.2.1 _ (max_sub_one_pos t)

theorem gClamp_eq_zero (h : FnGood (n + 1)) {t : ℝ} (ht : (n : ℝ) + 4 ≤ t) : gClamp n t = 0 := by
  unfold gClamp
  rw [max_eq_left (by linarith)]
  exact h.1 _ (by push_cast; linarith)

theorem Jfn_antitone (h : FnGood (n + 1)) : Antitone (Jfn n) := by
  intro x x' hxx'
  unfold Jfn
  have hi : ∀ a b : ℝ, IntervalIntegrable (gClamp n) volume a b :=
    fun a b => (gClamp_continuous h).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi x x') (hi x' _)]
  have : 0 ≤ ∫ t in x..x', gClamp n t :=
    intervalIntegral.integral_nonneg hxx' fun t _ => gClamp_nonneg h t
  linarith

theorem Jfn_eq_zero (h : FnGood (n + 1)) {x : ℝ} (hx : (n : ℝ) + 4 ≤ x) : Jfn n x = 0 := by
  unfold Jfn
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_]
  · simp
  · rw [uIcc_of_ge hx] at ht
    exact gClamp_eq_zero h ht.1

theorem Jfn_nonneg (h : FnGood (n + 1)) (x : ℝ) : 0 ≤ Jfn n x := by
  have h1 := Jfn_antitone h (le_max_left x ((n : ℝ) + 4))
  rw [Jfn_eq_zero h (le_max_right _ _)] at h1
  exact h1

theorem Jfn_continuous (h : FnGood (n + 1)) : Continuous (Jfn n) := by
  have hc := intervalIntegral.continuous_primitive (μ := volume)
    (fun a b => (gClamp_continuous h).intervalIntegrable a b) ((n : ℝ) + 4)
  have : Jfn n = fun x => -∫ t in ((n : ℝ) + 4)..x, gClamp n t := by
    funext x; unfold Jfn; rw [intervalIntegral.integral_symm]
  rw [this]; exact hc.neg

/-- For `x ⩾ 2` the clamped and unclamped integrals agree. -/
theorem integral_eq_Jfn {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in x..((n : ℝ) + 4), fn (n + 1) (t - 1) = Jfn n x := by
  unfold Jfn
  refine intervalIntegral.integral_congr fun t ht => ?_
  have : 2 ≤ t := by
    have h4 : (2 : ℝ) ≤ (n : ℝ) + 4 := by have := n.cast_nonneg (α := ℝ); linarith
    rcases le_total x ((n : ℝ) + 4) with hle | hle
    · rw [uIcc_of_le hle] at ht; linarith [ht.1]
    · rw [uIcc_of_ge hle] at ht; linarith [ht.1]
  simp only [gClamp, max_eq_left this]

theorem fn_two_add_eq (s : ℝ) : fn (n + 2) s = Jfn n (max s (cLow (n + 2))) / s := by
  rw [fn_two_add, integral_eq_Jfn (le_trans (two_le_cLow _) (le_max_right _ _))]

theorem fnGood_step (h : FnGood (n + 1)) : FnGood (n + 2) := by
  have hfun : fn (n + 2) = fun s => Jfn n (max s (cLow (n + 2))) / s :=
    funext fun s => fn_two_add_eq s
  refine ⟨fun s hs => ?_, fun s hs => ?_, ?_, ?_⟩
  · rw [fn_two_add_eq, Jfn_eq_zero h (le_trans (by push_cast at hs ⊢; linarith) (le_max_left _ _))]
    simp
  · rw [fn_two_add_eq]; exact div_nonneg (Jfn_nonneg h _) hs.le
  · rw [hfun]
    exact ((Jfn_continuous h).comp (continuous_id.max continuous_const)).continuousOn.div
      continuousOn_id fun s hs => ne_of_gt hs
  · intro s hs s' hs' hss'
    rw [fn_two_add_eq, fn_two_add_eq]
    have h1 : Jfn n (max s' (cLow (n + 2))) ≤ Jfn n (max s (cLow (n + 2))) :=
      Jfn_antitone h (max_le_max hss' le_rfl)
    calc Jfn n (max s' (cLow (n + 2))) / s' ≤ Jfn n (max s (cLow (n + 2))) / s' :=
          div_le_div_of_nonneg_right h1 (le_of_lt hs')
      _ ≤ Jfn n (max s (cLow (n + 2))) / s :=
          div_le_div_of_nonneg_left (Jfn_nonneg h _) hs hss'

end Step

theorem fnGood : ∀ n : ℕ, 1 ≤ n → FnGood n
  | 0, h => absurd h (by norm_num)
  | 1, _ => fnGood_one
  | n + 2, _ => fnGood_step (fnGood (n + 1) (by omega))

/-- **B3** (the support): `f_n(s) = 0` for `s ⩾ n + 2`. -/
theorem fn_eq_zero {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : (n : ℝ) + 2 ≤ s) : fn n s = 0 :=
  (fnGood n hn).1 s hs

theorem fn_nonneg {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) : 0 ≤ fn n s :=
  (fnGood n hn).2.1 s hs

theorem fn_continuousOn {n : ℕ} (hn : 1 ≤ n) : ContinuousOn (fn n) (Ioi 0) :=
  (fnGood n hn).2.2.1

theorem fn_antitoneOn {n : ℕ} (hn : 1 ≤ n) : AntitoneOn (fn n) (Ioi 0) :=
  (fnGood n hn).2.2.2

/-! ### The recursion with `∫^∞` -/

theorem gClamp_integrableOn {n : ℕ} (h : FnGood (n + 1)) (y : ℝ) :
    IntegrableOn (gClamp n) (Ioi y) := by
  have h1 : IntegrableOn (gClamp n) (Icc y ((n : ℝ) + 4)) :=
    (gClamp_continuous h).integrableOn_Icc
  have h2 : IntegrableOn (gClamp n) (Ioi ((n : ℝ) + 4)) :=
    (integrableOn_zero).congr_fun (fun t ht => (gClamp_eq_zero h (le_of_lt ht)).symm)
      measurableSet_Ioi
  refine (h1.union h2).mono_set fun t ht => ?_
  rcases le_or_gt t ((n : ℝ) + 4) with h4 | h4
  · exact Or.inl ⟨le_of_lt ht, h4⟩
  · exact Or.inr h4

theorem setIntegral_gClamp {n : ℕ} (h : FnGood (n + 1)) (x : ℝ) :
    ∫ t in Ioi x, gClamp n t = Jfn n x := by
  have hzero : ∀ y : ℝ, (n : ℝ) + 4 ≤ y → ∫ t in Ioi y, gClamp n t = 0 := fun y hy => by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℝ))
      fun t ht => gClamp_eq_zero h (le_trans hy (le_of_lt ht))]
    simp
  rcases le_total x ((n : ℝ) + 4) with hx | hx
  · rw [← intervalIntegral.integral_interval_add_Ioi (gClamp_integrableOn h x)
      (gClamp_integrableOn h _), hzero _ le_rfl, add_zero]
    rfl
  · rw [hzero x hx, Jfn_eq_zero h hx]

/-- **The recursion** (16)–(17) of [BJS]: for `n ⩾ 2` and `s > 0`,
`s·f_n(s) = ∫_{max(s, c_n)}^∞ f_{n−1}(t − 1) dt`. For odd `n` and `s ⩽ 3` the lower limit
is `3`, which is (17). -/
theorem fn_recursion (n : ℕ) {s : ℝ} (hs : 0 < s) :
    s * fn (n + 2) s = ∫ t in Ioi (max s (cLow (n + 2))), fn (n + 1) (t - 1) := by
  have h := fnGood (n + 1) (by omega)
  have hx : 2 ≤ max s (cLow (n + 2)) := le_trans (two_le_cLow _) (le_max_right _ _)
  rw [setIntegral_congr_fun measurableSet_Ioi (g := gClamp n) fun t ht => by
      simp only [gClamp, max_eq_left (le_trans hx (le_of_lt ht))],
    setIntegral_gClamp h, fn_two_add_eq]
  field_simp

/-! ### B6: the geometric decay -/

/-- The threshold of (18): `1` for odd `n`, `2` for even `n`. -/
noncomputable def thr (n : ℕ) : ℝ := if n % 2 = 1 then 1 else 2

theorem one_le_thr (n : ℕ) : 1 ≤ thr n := by unfold thr; split_ifs <;> norm_num

theorem thr_le_two (n : ℕ) : thr n ≤ 2 := by unfold thr; split_ifs <;> norm_num

theorem thr_succ_le (n : ℕ) : thr (n + 1) ≤ cLow (n + 2) - 1 := by
  unfold thr cLow
  split_ifs <;> norm_num
  omega

/-- The constant `κ = 0.9607`. -/
theorem Hfn_max_le (n : ℕ) {s : ℝ} (hs : thr (n + 2) ≤ s) :
    Hfn (max s (cLow (n + 2))) ≤ 9607 / 10000 * s * hfn s := by
  unfold thr at hs
  unfold cLow
  split_ifs with h
  · simp only [h, ↓reduceIte] at hs
    rcases le_total s 3 with h3 | h3
    · rw [max_eq_right h3]
      have := Hfn_three_le hs h3
      have : 0 ≤ s * hfn s := mul_nonneg (by linarith) (hfn_nonneg s)
      nlinarith
    · rw [max_eq_left h3]; exact Hfn_le (by linarith)
  · simp only [h, ↓reduceIte] at hs
    rw [max_eq_left hs]; exact Hfn_le hs

theorem integral_fn_le {n : ℕ} (h : FnGood (n + 1)) {K : ℝ} (hK : 0 ≤ K)
    (hP : ∀ u : ℝ, thr (n + 1) ≤ u → fn (n + 1) u ≤ K * hfn u) {x : ℝ}
    (hx : cLow (n + 2) ≤ x) : Jfn n x ≤ K * Hfn x := by
  have hx2 : 2 ≤ x := le_trans (two_le_cLow _) hx
  rcases le_total x ((n : ℝ) + 4) with hU | hU
  · have hg : Continuous fun t : ℝ => K * hfn (t - 1) :=
      continuous_const.mul (hfn_continuous.comp (continuous_id.sub continuous_const))
    calc Jfn n x ≤ ∫ t in x..((n : ℝ) + 4), K * hfn (t - 1) := by
          refine intervalIntegral.integral_mono_on hU
            ((gClamp_continuous h).intervalIntegrable _ _) (hg.intervalIntegrable _ _)
            fun t ht => ?_
          have ht2 : 2 ≤ t := le_trans hx2 ht.1
          simp only [gClamp, max_eq_left ht2]
          exact hP _ (by linarith [thr_succ_le n, ht.1])
      _ = K * ∫ u in (x - 1)..((n : ℝ) + 4 - 1), hfn u := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_comp_sub_right (fun u => hfn u)]
      _ ≤ K * Hfn x := by
          refine mul_le_mul_of_nonneg_left ?_ hK
          unfold Hfn
          rw [intervalIntegral.integral_of_le (by linarith)]
          exact setIntegral_mono_set (integrableOn_hfn _)
            (Filter.Eventually.of_forall fun u => hfn_nonneg u)
            (Filter.Eventually.of_forall fun u (hu : u ∈ Ioc _ _) => Ioc_subset_Ioi_self hu)
  · rw [Jfn_eq_zero h hU]
    exact mul_nonneg hK (Hfn_nonneg x)

theorem fn_one_le {s : ℝ} (hs : 1 ≤ s) : fn 1 s ≤ 2 * exp 2 * (9607 / 10000) ^ (1 - 1) * hfn s := by
  simp only [Nat.sub_self, pow_zero, mul_one]
  show max (3 - s) 0 / s ≤ 2 * exp 2 * hfn s
  have hs0 : 0 < s := by linarith
  rcases le_total s 2 with h2 | h2
  · rw [hfn_of_le_two h2, mul_assoc, ← exp_add]
    norm_num
    rw [div_le_iff₀ hs0]
    exact max_le (by linarith) (by linarith)
  · rcases le_total s 3 with h3 | h3
    · rw [hfn_of_mem h2 h3, mul_assoc, ← exp_add, max_eq_left (by linarith)]
      have he : exp (-1) ≤ exp (2 + -s) := exp_le_exp.mpr (by linarith)
      have h1 := exp_neg_one_mem.1
      rw [div_le_iff₀ hs0]
      nlinarith
    · rw [max_eq_right (by linarith), zero_div]
      exact mul_nonneg (by positivity) (hfn_nonneg s)

/-- The decay, all parities at once. -/
theorem fn_decay : ∀ n : ℕ, 1 ≤ n → ∀ s : ℝ, thr n ≤ s →
    fn n s ≤ 2 * exp 2 * (9607 / 10000) ^ (n - 1) * hfn s
  | 0, h => absurd h (by norm_num)
  | 1, _ => fun s hs => fn_one_le (by simpa [thr] using hs)
  | n + 2, _ => fun s hs => by
      have hgood := fnGood (n + 1) (by omega)
      have hP := fn_decay (n + 1) (by omega)
      have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) (le_trans (one_le_thr _) hs)
      have hK : (0 : ℝ) ≤ 2 * exp 2 * (9607 / 10000) ^ (n + 1 - 1) := by positivity
      have hJ := integral_fn_le hgood hK hP (le_max_right s (cLow (n + 2)))
      have hH := Hfn_max_le n hs
      rw [fn_two_add_eq, div_le_iff₀ hs0]
      have hstep : 2 * exp 2 * (9607 / 10000) ^ (n + 1 - 1) * Hfn (max s (cLow (n + 2))) ≤
          2 * exp 2 * (9607 / 10000) ^ (n + 1 - 1) * (9607 / 10000 * s * hfn s) :=
        mul_le_mul_of_nonneg_left hH hK
      have : (2 * exp 2 * (9607 / 10000 : ℝ) ^ (n + 2 - 1) * hfn s) * s =
          2 * exp 2 * (9607 / 10000) ^ (n + 1 - 1) * (9607 / 10000 * s * hfn s) := by
        rw [show n + 2 - 1 = (n + 1 - 1) + 1 by omega, pow_succ]; ring
      rw [this]
      exact hJ.trans hstep

/-- **B6** for odd `n` ([BJS] (18) with Lemma 8): `f_n(s) ⩽ 2e²κ^{n−1}h(s)` for `s ⩾ 1`,
with `κ = 0.9607`. -/
theorem fn_le_of_odd {n : ℕ} (hn : n % 2 = 1) {s : ℝ} (hs : 1 ≤ s) :
    fn n s ≤ 2 * exp 2 * (9607 / 10000) ^ (n - 1) * hfn s :=
  fn_decay n (by omega) s (by simpa [thr, hn] using hs)

/-- **B6** for even `n ⩾ 2`: `f_n(s) ⩽ 2e²κ^{n−1}h(s)` for `s ⩾ 2`. -/
theorem fn_le_of_even {n : ℕ} (hn : n % 2 = 0) (hn2 : 2 ≤ n) {s : ℝ} (hs : 2 ≤ s) :
    fn n s ≤ 2 * exp 2 * (9607 / 10000) ^ (n - 1) * hfn s :=
  fn_decay n (by omega) s (le_trans (thr_le_two n) hs)

/-! ### Summability -/

theorem kappa_lt_one : (9607 / 10000 : ℝ) < 1 := by norm_num

/-- For `s ⩾ 2`, `Σ_{n⩾1} f_n(s)` converges, with sum at most `2e²h(s)/(1 − κ)`. -/
theorem fn_summable_and_tsum_le {s : ℝ} (hs : 2 ≤ s) :
    Summable (fun n : ℕ => fn (n + 1) s) ∧
      ∑' n : ℕ, fn (n + 1) s ≤ 2 * exp 2 * hfn s / (1 - 9607 / 10000) := by
  have hg : Summable (fun n : ℕ => 2 * exp 2 * hfn s * (9607 / 10000 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) kappa_lt_one).mul_left _
  have hle : ∀ n : ℕ, fn (n + 1) s ≤ 2 * exp 2 * hfn s * (9607 / 10000 : ℝ) ^ n := fun n => by
    have := fn_decay (n + 1) (by omega) s (le_trans (thr_le_two _) hs)
    simpa [mul_comm, mul_assoc, mul_left_comm] using this
  have h0 : ∀ n : ℕ, 0 ≤ fn (n + 1) s := fun n => fn_nonneg (by omega) (by linarith)
  have hsum : Summable (fun n : ℕ => fn (n + 1) s) := hg.of_nonneg_of_le h0 hle
  refine ⟨hsum, ?_⟩
  calc ∑' n : ℕ, fn (n + 1) s ≤ ∑' n : ℕ, 2 * exp 2 * hfn s * (9607 / 10000 : ℝ) ^ n :=
        hsum.tsum_le_tsum hle hg
    _ = 2 * exp 2 * hfn s / (1 - 9607 / 10000) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) kappa_lt_one]; ring

/-- For `s ⩾ 1`, the odd-index series `Σ_{n⩾0} f_{2n+1}(s)` converges, with sum at most
`2e²h(s)/(1 − κ)`. -/
theorem fn_odd_summable_and_tsum_le {s : ℝ} (hs : 1 ≤ s) :
    Summable (fun n : ℕ => fn (2 * n + 1) s) ∧
      ∑' n : ℕ, fn (2 * n + 1) s ≤ 2 * exp 2 * hfn s / (1 - 9607 / 10000) := by
  have hg : Summable (fun n : ℕ => 2 * exp 2 * hfn s * (9607 / 10000 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) kappa_lt_one).mul_left _
  have hc : 0 ≤ 2 * exp 2 * hfn s := by have := hfn_nonneg s; positivity
  have hle : ∀ n : ℕ, fn (2 * n + 1) s ≤ 2 * exp 2 * hfn s * (9607 / 10000 : ℝ) ^ n :=
    fun n => by
      have h1 := fn_le_of_odd (n := 2 * n + 1) (by omega) hs
      have h2 : (9607 / 10000 : ℝ) ^ (2 * n + 1 - 1) ≤ (9607 / 10000 : ℝ) ^ n :=
        pow_le_pow_of_le_one (by norm_num) kappa_lt_one.le (by omega)
      calc fn (2 * n + 1) s ≤ 2 * exp 2 * (9607 / 10000) ^ (2 * n + 1 - 1) * hfn s := h1
        _ = 2 * exp 2 * hfn s * (9607 / 10000 : ℝ) ^ (2 * n + 1 - 1) := by ring
        _ ≤ 2 * exp 2 * hfn s * (9607 / 10000 : ℝ) ^ n := mul_le_mul_of_nonneg_left h2 hc
  have h0 : ∀ n : ℕ, 0 ≤ fn (2 * n + 1) s := fun n => fn_nonneg (by omega) (by linarith)
  have hsum : Summable (fun n : ℕ => fn (2 * n + 1) s) := hg.of_nonneg_of_le h0 hle
  refine ⟨hsum, ?_⟩
  calc ∑' n : ℕ, fn (2 * n + 1) s ≤ ∑' n : ℕ, 2 * exp 2 * hfn s * (9607 / 10000 : ℝ) ^ n :=
        hsum.tsum_le_tsum hle hg
    _ = 2 * exp 2 * hfn s / (1 - 9607 / 10000) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) kappa_lt_one]; ring

end LinearSieveFn

end PsiQ2
