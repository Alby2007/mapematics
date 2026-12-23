import PsiQ2.SophieGermain.LowerBound.LinearSieveFn

/-!
# The linear sieve, part 3: `𝔽` and `𝕗` as series (Brief 79)

**Unconditional file.** This is Stage C, nodes C1–C4, of the proof of
`linearSieve_obligation` (blueprint §34.2 of `docs/sg_character_large_sieve.md`;
the record is §36). Everything here is about explicit real functions built from the
`f_n` of `LinearSieveFn.lean`. No obligation changes status, and the linear sieve is not
yet proved.

* **C1.** `FF s = 1 + Σ_{n odd} f_n(s)` and `ff s = 1 − Σ_{n even ⩾ 2} f_n(s)` for
  `s ⩾ 2`, with `ff = 0` on `(−∞, 2)`. They are summable and continuous on `[1, ∞)` and
  `[2, ∞)`, with `1 ⩽ 𝔽`, `𝕗 ⩽ 1` and `|𝔽 − 1|, |𝕗 − 1| ⩽ 2e²h/(1 − κ)`.
* **C2.** `s𝔽(s) = A` on `[1, 3]` with `A = 3𝔽(3) = 3 + 3Σ_{n odd ⩾ 3} f_n(3)`;
  `s𝔽(s) = A + ∫_3^s 𝕗(t − 1) dt` for `s ⩾ 3`; `s𝕗(s) = 2𝕗(2) + ∫_2^s 𝔽(t − 1) dt`
  for `s ⩾ 2`.
* **C3.** `s²(𝔽(s) − 1) → 0` and `s²(1 − 𝕗(s)) → 0`.
* **C4.** `𝕗(2) = 0`, by the adjoint `Λ(s) = (s − 1)P(s) − ∫_{s−1}^s P` for
  `P = s(𝔽 − 𝕗)` (§36.1). The derivation is the builder's (Brief 77), not a citation.
-/

namespace PsiQ2

open Real MeasureTheory Set intervalIntegral Filter Topology

namespace LinearSieveFF

open LinearSieveFn

/-! ### Domination -/

theorem hfn_le_exp_neg_two (s : ℝ) : hfn s ≤ exp (-2) := by
  unfold hfn
  have h1 : exp (-max s 2) ≤ exp (-2) := exp_le_exp.mpr (by linarith [le_max_right s 2])
  have h2 : 3 / max s 3 ≤ 1 := by
    rw [div_le_one (lt_of_lt_of_le (by norm_num) (le_max_right s 3))]; exact le_max_right s 3
  have h3 : 0 ≤ 3 / max s 3 :=
    div_nonneg (by norm_num) (le_trans (by norm_num) (le_max_right s 3))
  calc exp (-max s 2) * (3 / max s 3) ≤ exp (-2) * 1 := mul_le_mul h1 h2 h3 (exp_pos _).le
    _ = exp (-2) := mul_one _

theorem summable_geom_two : Summable (fun n : ℕ => 2 * (9607 / 10000 : ℝ) ^ n) :=
  (summable_geometric_of_lt_one (by norm_num) kappa_lt_one).mul_left 2

theorem exp_two_mul_exp_neg_two : exp 2 * exp (-2) = 1 := by rw [← exp_add]; simp

theorem fn_odd_le_geom (n : ℕ) {s : ℝ} (hs : 1 ≤ s) :
    fn (2 * n + 1) s ≤ 2 * (9607 / 10000 : ℝ) ^ n := by
  have h1 := fn_le_of_odd (n := 2 * n + 1) (by omega) hs
  have h3 : (9607 / 10000 : ℝ) ^ (2 * n + 1 - 1) ≤ (9607 / 10000) ^ n :=
    pow_le_pow_of_le_one (by norm_num) kappa_lt_one.le (by omega)
  calc fn (2 * n + 1) s ≤ 2 * exp 2 * (9607 / 10000) ^ (2 * n + 1 - 1) * hfn s := h1
    _ ≤ 2 * exp 2 * (9607 / 10000) ^ (2 * n + 1 - 1) * exp (-2) := by
        gcongr; exact hfn_le_exp_neg_two s
    _ = 2 * (exp 2 * exp (-2)) * (9607 / 10000) ^ (2 * n + 1 - 1) := by ring
    _ = 2 * (9607 / 10000) ^ (2 * n + 1 - 1) := by rw [exp_two_mul_exp_neg_two, mul_one]
    _ ≤ 2 * (9607 / 10000) ^ n := by linarith

theorem fn_even_le_geom (n : ℕ) {s : ℝ} (hs : 2 ≤ s) :
    fn (2 * n + 2) s ≤ 2 * (9607 / 10000 : ℝ) ^ n := by
  have h1 := fn_le_of_even (n := 2 * n + 2) (by omega) (by omega) hs
  have h3 : (9607 / 10000 : ℝ) ^ (2 * n + 2 - 1) ≤ (9607 / 10000) ^ n :=
    pow_le_pow_of_le_one (by norm_num) kappa_lt_one.le (by omega)
  calc fn (2 * n + 2) s ≤ 2 * exp 2 * (9607 / 10000) ^ (2 * n + 2 - 1) * hfn s := h1
    _ ≤ 2 * exp 2 * (9607 / 10000) ^ (2 * n + 2 - 1) * exp (-2) := by
        gcongr; exact hfn_le_exp_neg_two s
    _ = 2 * (exp 2 * exp (-2)) * (9607 / 10000) ^ (2 * n + 2 - 1) := by ring
    _ = 2 * (9607 / 10000) ^ (2 * n + 2 - 1) := by rw [exp_two_mul_exp_neg_two, mul_one]
    _ ≤ 2 * (9607 / 10000) ^ n := by linarith

theorem fn_odd_nonneg (n : ℕ) {s : ℝ} (hs : 1 ≤ s) : 0 ≤ fn (2 * n + 1) s :=
  fn_nonneg (by omega) (by linarith)

theorem fn_even_nonneg (n : ℕ) {s : ℝ} (hs : 2 ≤ s) : 0 ≤ fn (2 * n + 2) s :=
  fn_nonneg (by omega) (by linarith)

theorem summable_fn_odd {s : ℝ} (hs : 1 ≤ s) : Summable (fun n : ℕ => fn (2 * n + 1) s) :=
  summable_geom_two.of_nonneg_of_le (fun n => fn_odd_nonneg n hs) fun n => fn_odd_le_geom n hs

theorem summable_fn_even {s : ℝ} (hs : 2 ≤ s) : Summable (fun n : ℕ => fn (2 * n + 2) s) :=
  summable_geom_two.of_nonneg_of_le (fun n => fn_even_nonneg n hs) fun n => fn_even_le_geom n hs

/-! ### C1: the definitions -/

/-- `𝔽(s) = 1 + Σ_{n odd} f_n(s)` ([BJS] (13)). Meaningful for `s ⩾ 1`. -/
noncomputable def FF (s : ℝ) : ℝ := 1 + ∑' n : ℕ, fn (2 * n + 1) s

/-- `𝕗(s) = 1 − Σ_{n even ⩾ 2} f_n(s)` for `s ⩾ 2` ([BJS] (14)), and `0` for `s < 2`. -/
noncomputable def ff (s : ℝ) : ℝ := if 2 ≤ s then 1 - ∑' n : ℕ, fn (2 * n + 2) s else 0

theorem ff_of_ge {s : ℝ} (hs : 2 ≤ s) : ff s = 1 - ∑' n : ℕ, fn (2 * n + 2) s := by
  unfold ff; simp only [hs, ↓reduceIte]

theorem ff_of_lt {s : ℝ} (hs : s < 2) : ff s = 0 := by
  unfold ff; simp only [not_le.mpr hs, ↓reduceIte]

theorem continuousOn_tsum_odd :
    ContinuousOn (fun s => ∑' n : ℕ, fn (2 * n + 1) s) (Ici 1) :=
  continuousOn_tsum (fun n => (fn_continuousOn (by omega)).mono fun s (hs : 1 ≤ s) =>
      show (0 : ℝ) < s by linarith)
    summable_geom_two fun n s hs => by
      rw [Real.norm_eq_abs, abs_of_nonneg (fn_odd_nonneg n hs)]; exact fn_odd_le_geom n hs

theorem continuousOn_tsum_even :
    ContinuousOn (fun s => ∑' n : ℕ, fn (2 * n + 2) s) (Ici 2) :=
  continuousOn_tsum (fun n => (fn_continuousOn (by omega)).mono fun s (hs : 2 ≤ s) =>
      show (0 : ℝ) < s by linarith)
    summable_geom_two fun n s hs => by
      rw [Real.norm_eq_abs, abs_of_nonneg (fn_even_nonneg n hs)]; exact fn_even_le_geom n hs

/-- **C1**: `𝔽` is continuous on `[1, ∞)`. -/
theorem FF_continuousOn : ContinuousOn FF (Ici 1) :=
  continuousOn_const.add continuousOn_tsum_odd

/-- **C1**: `𝕗` is continuous on `[2, ∞)`. -/
theorem ff_continuousOn : ContinuousOn ff (Ici 2) :=
  (continuousOn_const.sub continuousOn_tsum_even).congr fun _ hs => ff_of_ge hs

/-! ### C1: the bounds -/

theorem one_le_FF {s : ℝ} (hs : 1 ≤ s) : 1 ≤ FF s :=
  le_add_of_nonneg_right (tsum_nonneg fun n => fn_odd_nonneg n hs)

theorem ff_le_one {s : ℝ} (hs : 2 ≤ s) : ff s ≤ 1 := by
  have : 0 ≤ ∑' n : ℕ, fn (2 * n + 2) s := tsum_nonneg fun n => fn_even_nonneg n hs
  rw [ff_of_ge hs]; linarith

theorem FF_sub_one_le {s : ℝ} (hs : 1 ≤ s) :
    FF s - 1 ≤ 2 * exp 2 * hfn s / (1 - 9607 / 10000) := by
  have := (fn_odd_summable_and_tsum_le hs).2
  unfold FF; linarith

theorem tsum_fn_even_le {s : ℝ} (hs : 2 ≤ s) :
    ∑' n : ℕ, fn (2 * n + 2) s ≤ 2 * exp 2 * hfn s / (1 - 9607 / 10000) := by
  have hg : Summable (fun n : ℕ => 2 * exp 2 * hfn s * (9607 / 10000 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) kappa_lt_one).mul_left _
  have hc : 0 ≤ 2 * exp 2 * hfn s := by have := hfn_nonneg s; positivity
  have hle : ∀ n : ℕ, fn (2 * n + 2) s ≤ 2 * exp 2 * hfn s * (9607 / 10000 : ℝ) ^ n :=
    fun n => by
      have h1 := fn_le_of_even (n := 2 * n + 2) (by omega) (by omega) hs
      have h2 : (9607 / 10000 : ℝ) ^ (2 * n + 2 - 1) ≤ (9607 / 10000 : ℝ) ^ n :=
        pow_le_pow_of_le_one (by norm_num) kappa_lt_one.le (by omega)
      calc fn (2 * n + 2) s ≤ 2 * exp 2 * (9607 / 10000) ^ (2 * n + 2 - 1) * hfn s := h1
        _ = 2 * exp 2 * hfn s * (9607 / 10000 : ℝ) ^ (2 * n + 2 - 1) := by ring
        _ ≤ 2 * exp 2 * hfn s * (9607 / 10000 : ℝ) ^ n := mul_le_mul_of_nonneg_left h2 hc
  calc ∑' n : ℕ, fn (2 * n + 2) s ≤ ∑' n : ℕ, 2 * exp 2 * hfn s * (9607 / 10000 : ℝ) ^ n :=
        (summable_fn_even hs).tsum_le_tsum hle hg
    _ = 2 * exp 2 * hfn s / (1 - 9607 / 10000) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) kappa_lt_one]; ring

theorem one_sub_ff_le {s : ℝ} (hs : 2 ≤ s) :
    1 - ff s ≤ 2 * exp 2 * hfn s / (1 - 9607 / 10000) := by
  rw [ff_of_ge hs]; linarith [tsum_fn_even_le hs]

/-- **C1**, the explicit bound for `𝔽`: `|𝔽(s) − 1| ⩽ 2e²h(s)/(1 − κ)` for `s ⩾ 1`. -/
theorem abs_FF_sub_one_le {s : ℝ} (hs : 1 ≤ s) :
    |FF s - 1| ≤ 2 * exp 2 * hfn s / (1 - 9607 / 10000) := by
  rw [abs_of_nonneg (by linarith [one_le_FF hs])]; exact FF_sub_one_le hs

/-- **C1**, the explicit bound for `𝕗`: `|𝕗(s) − 1| ⩽ 2e²h(s)/(1 − κ)` for `s ⩾ 2`. -/
theorem abs_ff_sub_one_le {s : ℝ} (hs : 2 ≤ s) :
    |ff s - 1| ≤ 2 * exp 2 * hfn s / (1 - 9607 / 10000) := by
  rw [abs_sub_comm, abs_of_nonneg (by linarith [ff_le_one hs])]; exact one_sub_ff_le hs

/-! ### Termwise integration -/

theorem fn_comp_sub_continuousOn {k : ℕ} (hk : 1 ≤ k) {a b : ℝ} (ha : 1 < a) :
    ContinuousOn (fun t => fn k (t - 1)) (Icc a b) :=
  (fn_continuousOn hk).comp (continuousOn_id.sub continuousOn_const) fun t ht =>
    show (0 : ℝ) < t - 1 by linarith [ht.1]

/-- Termwise integration of a series dominated by `2κ^n` on a compact interval. -/
theorem hasSum_integral_geom {F : ℕ → ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ∀ n, ContinuousOn (F n) (Icc a b))
    (hb : ∀ n, ∀ t ∈ Icc a b, |F n t| ≤ 2 * (9607 / 10000 : ℝ) ^ n) :
    HasSum (fun n => ∫ t in a..b, F n t) (∫ t in a..b, ∑' n, F n t) := by
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n _ => 2 * (9607 / 10000 : ℝ) ^ n) (fun n => ?_) (fun n => ?_) ?_ ?_ ?_
  · rw [uIoc_of_le hab]
    exact ((hc n).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · refine Filter.Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le hab] at ht
    rw [Real.norm_eq_abs]; exact hb n t (Ioc_subset_Icc_self ht)
  · exact Filter.Eventually.of_forall fun _ _ => summable_geom_two
  · exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le hab] at ht
    exact (summable_geom_two.of_norm_bounded fun n => by
      rw [Real.norm_eq_abs]; exact hb n t (Ioc_subset_Icc_self ht)).hasSum

/-! ### C2: the integral system -/

theorem cLow_odd (n : ℕ) : cLow (2 * n + 1 + 2) = 3 := by
  unfold cLow
  have : (2 * n + 1 + 2) % 2 = 1 := by omega
  simp only [this, ↓reduceIte]

theorem cLow_even (n : ℕ) : cLow (2 * n + 2) = 2 := by
  unfold cLow
  have : ¬ (2 * n + 2) % 2 = 1 := by omega
  simp only [this, ↓reduceIte]

theorem mul_fn_odd_succ (n : ℕ) {s : ℝ} (hs : 0 < s) :
    s * fn (2 * n + 1 + 2) s = Jfn (2 * n + 1) (max s 3) := by
  rw [fn_two_add_eq, cLow_odd]; field_simp

theorem mul_fn_even (n : ℕ) {s : ℝ} (hs : 0 < s) :
    s * fn (2 * n + 2) s = Jfn (2 * n) (max s 2) := by
  rw [fn_two_add_eq, cLow_even]; field_simp

/-- `J(x) = J(y) + ∫_x^y f_{m+1}(t − 1) dt` for `x, y ⩾ 2`. -/
theorem Jfn_sub (m : ℕ) {x y : ℝ} (hx : 2 ≤ x) (hy : 2 ≤ y) :
    Jfn m x = Jfn m y + ∫ t in x..y, fn (m + 1) (t - 1) := by
  have h := fnGood (m + 1) (by omega)
  unfold Jfn
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((gClamp_continuous h).intervalIntegrable x y) ((gClamp_continuous h).intervalIntegrable y _),
    add_comm]
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  have : 2 ≤ t := le_trans (le_inf hx hy) ht.1
  simp only [gClamp, max_eq_left this]

theorem summable_fn_odd_shift {s : ℝ} (hs : 1 ≤ s) :
    Summable (fun n : ℕ => fn (2 * n + 1 + 2) s) :=
  ((summable_nat_add_iff 1).mpr (summable_fn_odd hs)).congr fun n => by
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring]

theorem FF_eq_shift {s : ℝ} (hs : 1 ≤ s) :
    FF s = 1 + (fn 1 s + ∑' n : ℕ, fn (2 * n + 1 + 2) s) := by
  unfold FF
  rw [(summable_fn_odd hs).tsum_eq_zero_add]
  congr 2

theorem mul_FF_eq_aux {s : ℝ} (h1 : 1 ≤ s) (h3 : s ≤ 3) :
    s * FF s = 3 + ∑' n : ℕ, Jfn (2 * n + 1) 3 := by
  have hs0 : 0 < s := by linarith
  have e1 : s * fn 1 s = 3 - s := by
    show s * (max (3 - s) 0 / s) = 3 - s
    rw [max_eq_left (by linarith)]; field_simp
  have e2 : ∀ n : ℕ, s * fn (2 * n + 1 + 2) s = Jfn (2 * n + 1) 3 := fun n => by
    rw [mul_fn_odd_succ n hs0, max_eq_right h3]
  rw [FF_eq_shift h1, mul_add, mul_add, mul_one, ← tsum_mul_left, e1, tsum_congr e2]
  ring

/-- The constant `A = 3𝔽(3)` of C2. -/
noncomputable def Aconst : ℝ := 3 * FF 3

/-- `A = 3 + 3Σ_{n odd ⩾ 3} f_n(3)`. -/
theorem Aconst_eq : Aconst = 3 + 3 * ∑' n : ℕ, fn (2 * n + 3) 3 := by
  unfold Aconst
  rw [FF_eq_shift (by norm_num)]
  have : fn 1 3 = 0 := by show max (3 - 3) 0 / 3 = 0; norm_num
  rw [this, zero_add, mul_add, mul_one]

/-- **C2**, first identity: `s𝔽(s) = A` on `[1, 3]`. -/
theorem mul_FF_eq_Aconst {s : ℝ} (h1 : 1 ≤ s) (h3 : s ≤ 3) : s * FF s = Aconst := by
  rw [mul_FF_eq_aux h1 h3, Aconst, mul_FF_eq_aux (by norm_num) le_rfl]

theorem summable_Jfn_odd : Summable (fun n : ℕ => Jfn (2 * n + 1) 3) :=
  ((summable_fn_odd_shift (s := 3) (by norm_num)).mul_left 3).congr fun n => by
    rw [mul_fn_odd_succ n (by norm_num : (0 : ℝ) < 3), max_self]

theorem summable_Jfn_even : Summable (fun n : ℕ => Jfn (2 * n) 2) :=
  ((summable_fn_even (s := 2) le_rfl).mul_left 2).congr fun n => by
    rw [mul_fn_even n (by norm_num : (0 : ℝ) < 2), max_self]

/-- **C2**, second identity: `s𝔽(s) = A + ∫_3^s 𝕗(t − 1) dt` for `s ⩾ 3`. -/
theorem mul_FF_eq_integral {s : ℝ} (hs : 3 ≤ s) :
    s * FF s = Aconst + ∫ t in (3 : ℝ)..s, ff (t - 1) := by
  have hs0 : 0 < s := by linarith
  -- the series of integrals
  have hF : HasSum (fun n : ℕ => ∫ t in (3 : ℝ)..s, fn (2 * n + 2) (t - 1))
      (∫ t in (3 : ℝ)..s, ∑' n : ℕ, fn (2 * n + 2) (t - 1)) :=
    hasSum_integral_geom hs (fun n => fn_comp_sub_continuousOn (by omega) (by norm_num))
      fun n t ht => by
        rw [abs_of_nonneg (fn_even_nonneg n (by linarith [ht.1]))]
        exact fn_even_le_geom n (by linarith [ht.1])
  -- the terms
  have e1 : s * fn 1 s = 0 := by
    show s * (max (3 - s) 0 / s) = 0
    rw [max_eq_right (by linarith)]; simp
  have e2 : ∀ n : ℕ, s * fn (2 * n + 1 + 2) s =
      Jfn (2 * n + 1) 3 - ∫ t in (3 : ℝ)..s, fn (2 * n + 2) (t - 1) := fun n => by
    have h := Jfn_sub (2 * n + 1) (x := 3) (y := s) (by norm_num) (by linarith)
    rw [show 2 * n + 1 + 1 = 2 * n + 2 by ring] at h
    rw [mul_fn_odd_succ n hs0, max_eq_left hs]
    linarith
  have hA : Aconst = 3 + ∑' n : ℕ, Jfn (2 * n + 1) 3 := by
    rw [Aconst, mul_FF_eq_aux (by norm_num) le_rfl]
  -- the integral of 𝕗(t − 1)
  have hint : IntervalIntegrable (fun t => ∑' n : ℕ, fn (2 * n + 2) (t - 1)) volume 3 s := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hs]
    exact continuousOn_tsum_even.comp (continuousOn_id.sub continuousOn_const) fun t ht =>
      show (2 : ℝ) ≤ t - 1 by linarith [ht.1]
  have hff : ∫ t in (3 : ℝ)..s, ff (t - 1) =
      (s - 3) - ∫ t in (3 : ℝ)..s, ∑' n : ℕ, fn (2 * n + 2) (t - 1) := by
    rw [intervalIntegral.integral_congr (g := fun t => 1 - ∑' n : ℕ, fn (2 * n + 2) (t - 1))
      fun t ht => by
        rw [uIcc_of_le hs] at ht
        exact ff_of_ge (by linarith [ht.1]),
      intervalIntegral.integral_sub intervalIntegrable_const hint]
    simp
  rw [FF_eq_shift (by linarith), mul_add, mul_add, mul_one, ← tsum_mul_left, e1, tsum_congr e2,
    summable_Jfn_odd.tsum_sub hF.summable, hF.tsum_eq, hff, hA]
  ring

/-- **C2**, third identity: `s𝕗(s) = 2𝕗(2) + ∫_2^s 𝔽(t − 1) dt` for `s ⩾ 2`. -/
theorem mul_ff_eq_integral {s : ℝ} (hs : 2 ≤ s) :
    s * ff s = 2 * ff 2 + ∫ t in (2 : ℝ)..s, FF (t - 1) := by
  have hs0 : 0 < s := by linarith
  have hF : HasSum (fun n : ℕ => ∫ t in (2 : ℝ)..s, fn (2 * n + 1) (t - 1))
      (∫ t in (2 : ℝ)..s, ∑' n : ℕ, fn (2 * n + 1) (t - 1)) :=
    hasSum_integral_geom hs (fun n => fn_comp_sub_continuousOn (by omega) (by norm_num))
      fun n t ht => by
        rw [abs_of_nonneg (fn_odd_nonneg n (by linarith [ht.1]))]
        exact fn_odd_le_geom n (by linarith [ht.1])
  have e2 : ∀ n : ℕ, s * fn (2 * n + 2) s =
      Jfn (2 * n) 2 - ∫ t in (2 : ℝ)..s, fn (2 * n + 1) (t - 1) := fun n => by
    have h := Jfn_sub (2 * n) (x := 2) (y := s) le_rfl hs
    rw [mul_fn_even n hs0, max_eq_left hs]
    linarith
  have h2 : 2 * ff 2 = 2 - ∑' n : ℕ, Jfn (2 * n) 2 := by
    rw [ff_of_ge le_rfl, mul_sub, mul_one, ← tsum_mul_left]
    congr 1
    exact tsum_congr fun n => by rw [mul_fn_even n (by norm_num), max_self]
  have hint : IntervalIntegrable (fun t => ∑' n : ℕ, fn (2 * n + 1) (t - 1)) volume 2 s := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hs]
    exact continuousOn_tsum_odd.comp (continuousOn_id.sub continuousOn_const) fun t ht =>
      show (1 : ℝ) ≤ t - 1 by linarith [ht.1]
  have hFF : ∫ t in (2 : ℝ)..s, FF (t - 1) =
      (s - 2) + ∫ t in (2 : ℝ)..s, ∑' n : ℕ, fn (2 * n + 1) (t - 1) := by
    unfold FF
    rw [intervalIntegral.integral_add intervalIntegrable_const hint]
    simp
  rw [ff_of_ge hs, mul_sub, mul_one, ← tsum_mul_left, tsum_congr e2,
    summable_Jfn_even.tsum_sub hF.summable, hF.tsum_eq, hFF, h2]
  ring

end LinearSieveFF

end PsiQ2
