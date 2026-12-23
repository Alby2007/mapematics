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

/-! ### C3: the limits -/

/-- The constant of the decay bounds, `2e²/(1 − κ)`. -/
noncomputable def cDecay : ℝ := 2 * exp 2 / (1 - 9607 / 10000)

theorem cDecay_pos : 0 < cDecay := by unfold cDecay; have := exp_pos 2; positivity

theorem decay_bound_eq {s : ℝ} (hs : 3 ≤ s) :
    2 * exp 2 * hfn s / (1 - 9607 / 10000) = cDecay * 3 * exp (-s) / s := by
  rw [hfn_of_ge hs]; unfold cDecay; field_simp

/-- **C3**, the explicit bound for `s ⩾ 3`: `|𝔽(s) − 1| ⩽ 3c·e^{−s}/s`, `c = 2e²/(1 − κ)`. -/
theorem abs_FF_sub_one_le_exp {s : ℝ} (hs : 3 ≤ s) :
    |FF s - 1| ≤ cDecay * 3 * exp (-s) / s := by
  rw [← decay_bound_eq hs]; exact abs_FF_sub_one_le (by linarith)

/-- **C3**, the explicit bound for `s ⩾ 3`: `|𝕗(s) − 1| ⩽ 3c·e^{−s}/s`. -/
theorem abs_ff_sub_one_le_exp {s : ℝ} (hs : 3 ≤ s) :
    |ff s - 1| ≤ cDecay * 3 * exp (-s) / s := by
  rw [← decay_bound_eq hs]; exact abs_ff_sub_one_le (by linarith)

theorem sq_mul_le {g : ℝ → ℝ} {s : ℝ} (hs : 3 ≤ s) (hg : |g s| ≤ cDecay * 3 * exp (-s) / s) :
    ‖s ^ 2 * g s‖ ≤ 3 * cDecay * (s ^ 1 * exp (-s)) := by
  have hs0 : 0 < s := by linarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < s ^ 2)]
  calc s ^ 2 * |g s| ≤ s ^ 2 * (cDecay * 3 * exp (-s) / s) :=
        mul_le_mul_of_nonneg_left hg (by positivity)
    _ = 3 * cDecay * (s ^ 1 * exp (-s)) := by field_simp

theorem tendsto_decay :
    Tendsto (fun s : ℝ => 3 * cDecay * (s ^ 1 * exp (-s))) atTop (𝓝 0) := by
  simpa using (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (3 * cDecay)

/-- **C3**: `s²(𝔽(s) − 1) → 0`. -/
theorem tendsto_sq_mul_FF_sub_one :
    Tendsto (fun s => s ^ 2 * (FF s - 1)) atTop (𝓝 0) :=
  squeeze_zero_norm' (eventually_atTop.mpr ⟨3, fun _ hs =>
    sq_mul_le (g := fun u => FF u - 1) hs (abs_FF_sub_one_le_exp hs)⟩) tendsto_decay

/-- **C3**: `s²(𝕗(s) − 1) → 0`. -/
theorem tendsto_sq_mul_ff_sub_one :
    Tendsto (fun s => s ^ 2 * (ff s - 1)) atTop (𝓝 0) :=
  squeeze_zero_norm' (eventually_atTop.mpr ⟨3, fun _ hs =>
    sq_mul_le (g := fun u => ff u - 1) hs (abs_ff_sub_one_le_exp hs)⟩) tendsto_decay

/-- **C3**: `s²(𝔽(s) − 𝕗(s)) → 0`. -/
theorem tendsto_sq_mul_FF_sub_ff :
    Tendsto (fun s => s ^ 2 * (FF s - ff s)) atTop (𝓝 0) := by
  have := tendsto_sq_mul_FF_sub_one.sub tendsto_sq_mul_ff_sub_one
  simp only [sub_zero] at this
  refine this.congr fun s => ?_
  ring

/-! ### C4: `𝕗(2) = 0` (§36.1) -/

/-- `P(u) = u(𝔽(u) − 𝕗(u))`. -/
noncomputable def Pfun (u : ℝ) : ℝ := u * (FF u - ff u)

/-- `P` clamped to `[2, ∞)`: `Pc(t) = P(max(t, 2))`, continuous on `ℝ`. -/
noncomputable def Pc (t : ℝ) : ℝ := Pfun (max t 2)

/-- `𝔽` clamped to `[1, ∞)`. -/
noncomputable def FFc (t : ℝ) : ℝ := FF (max t 1)

/-- `𝕗` clamped to `[2, ∞)`. -/
noncomputable def ffc (t : ℝ) : ℝ := ff (max t 2)

theorem FFc_continuous : Continuous FFc :=
  FF_continuousOn.comp_continuous (continuous_id.max continuous_const) fun t =>
    show (1 : ℝ) ≤ max t 1 from le_max_right t 1

theorem ffc_continuous : Continuous ffc :=
  ff_continuousOn.comp_continuous (continuous_id.max continuous_const) fun t =>
    show (2 : ℝ) ≤ max t 2 from le_max_right t 2

theorem Pfun_continuousOn : ContinuousOn Pfun (Ici 2) :=
  continuousOn_id.mul ((FF_continuousOn.mono (Ici_subset_Ici.mpr (by norm_num))).sub
    ff_continuousOn)

theorem Pc_continuous : Continuous Pc :=
  Pfun_continuousOn.comp_continuous (continuous_id.max continuous_const) fun t =>
    show (2 : ℝ) ≤ max t 2 from le_max_right t 2

theorem Pc_of_ge {t : ℝ} (ht : 2 ≤ t) : Pc t = t * (FF t - ff t) := by
  unfold Pc Pfun; rw [max_eq_left ht]

/-- The primitive `Φ(x) = ∫_0^x Pc`. -/
noncomputable def Phi (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, Pc t

theorem Phi_sub (a b : ℝ) : Phi b - Phi a = ∫ t in a..b, Pc t := by
  unfold Phi
  exact intervalIntegral.integral_interval_sub_left (Pc_continuous.intervalIntegrable _ _)
    (Pc_continuous.intervalIntegrable _ _)

theorem Phi_hasDerivAt (x : ℝ) : HasDerivAt Phi (Pc x) x :=
  (Pc_continuous.integral_hasStrictDerivAt 0 x).hasDerivAt

/-- The adjoint `Λ(s) = (s − 1)P(s) − ∫_{s−1}^s P`, in clamped form. -/
noncomputable def Lam (s : ℝ) : ℝ := (s - 1) * Pc s - (Phi s - Phi (s - 1))

theorem Lam_continuous : Continuous Lam := by
  have hPhi : Continuous Phi := continuous_iff_continuousAt.mpr fun x =>
    (Phi_hasDerivAt x).continuousAt
  unfold Lam
  exact ((continuous_id.sub continuous_const).mul Pc_continuous).sub
    (hPhi.sub (hPhi.comp (continuous_id.sub continuous_const)))

/-- `P` on `[3, ∞)` as given by C2, with continuous integrands. -/
noncomputable def Rfun (u : ℝ) : ℝ :=
  Aconst - 2 * ff 2 + (∫ t in (3 : ℝ)..u, ffc (t - 1)) - ∫ t in (2 : ℝ)..u, FFc (t - 1)

theorem Pc_eq_Rfun {u : ℝ} (hu : 3 ≤ u) : Pc u = Rfun u := by
  rw [Pc_of_ge (by linarith), mul_sub, mul_FF_eq_integral hu, mul_ff_eq_integral (by linarith)]
  unfold Rfun
  have h1 : ∫ t in (3 : ℝ)..u, ff (t - 1) = ∫ t in (3 : ℝ)..u, ffc (t - 1) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hu] at ht
    simp only [ffc, max_eq_left (by linarith [ht.1] : (2 : ℝ) ≤ t - 1)]
  have h2 : ∫ t in (2 : ℝ)..u, FF (t - 1) = ∫ t in (2 : ℝ)..u, FFc (t - 1) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by linarith)] at ht
    simp only [FFc, max_eq_left (by linarith [ht.1] : (1 : ℝ) ≤ t - 1)]
  rw [h1, h2]; ring

theorem Rfun_hasDerivAt (s : ℝ) : HasDerivAt Rfun (ffc (s - 1) - FFc (s - 1)) s := by
  have hc1 : Continuous fun t : ℝ => ffc (t - 1) :=
    ffc_continuous.comp (continuous_id.sub continuous_const)
  have hc2 : Continuous fun t : ℝ => FFc (t - 1) :=
    FFc_continuous.comp (continuous_id.sub continuous_const)
  have h1 := (hc1.integral_hasStrictDerivAt 3 s).hasDerivAt
  have h2 := (hc2.integral_hasStrictDerivAt 2 s).hasDerivAt
  have := ((hasDerivAt_const s (Aconst - 2 * ff 2)).add h1).sub h2
  rw [zero_add] at this
  exact this

theorem Pc_hasDerivAt {s : ℝ} (hs : 3 < s) : HasDerivAt Pc (ffc (s - 1) - FFc (s - 1)) s :=
  (Rfun_hasDerivAt s).congr_of_eventuallyEq
    (Filter.mem_of_superset (Ioi_mem_nhds hs) fun u (hu : 3 < u) => Pc_eq_Rfun hu.le)

theorem Lam_hasDerivAt {s : ℝ} (hs : 3 < s) : HasDerivAt Lam 0 s := by
  have hm := ((hasDerivAt_id s).sub_const 1).mul (Pc_hasDerivAt hs)
  have hP := Phi_hasDerivAt s
  have hP1 := (Phi_hasDerivAt (s - 1)).comp s ((hasDerivAt_id s).sub_const 1)
  have := hm.sub (hP.sub hP1)
  have h0 : 1 * Pc s + (id s - 1) * (ffc (s - 1) - FFc (s - 1)) -
      (Pc s - Pc (s - 1) * 1) = 0 := by
    have e1 : ffc (s - 1) = ff (s - 1) := by
      simp only [ffc, max_eq_left (by linarith : (2 : ℝ) ≤ s - 1)]
    have e2 : FFc (s - 1) = FF (s - 1) := by
      simp only [FFc, max_eq_left (by linarith : (1 : ℝ) ≤ s - 1)]
    rw [e1, e2, Pc_of_ge (by linarith : (2 : ℝ) ≤ s - 1), id]
    ring
  rw [h0] at this
  exact this

theorem Lam_const_Ioi {x y : ℝ} (hx : 3 < x) (hy : 3 < y) : Lam x = Lam y :=
  isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun _ hz => (Lam_hasDerivAt hz).differentiableAt.differentiableWithinAt)
    (fun _ hz => (Lam_hasDerivAt hz).deriv) (mem_Ioi.mpr hx) (mem_Ioi.mpr hy)

theorem Lam_const {s : ℝ} (hs : 3 ≤ s) : Lam s = Lam 3 := by
  have h3 : Lam 3 = Lam 4 := by
    have h1 : Tendsto Lam (𝓝[>] 3) (𝓝 (Lam 3)) :=
      (Lam_continuous.tendsto 3).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto Lam (𝓝[>] 3) (𝓝 (Lam 4)) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x (hx : 3 < x) =>
        Lam_const_Ioi (by norm_num) hx)
    exact tendsto_nhds_unique h1 h2
  rcases hs.lt_or_eq with h | h
  · rw [Lam_const_Ioi h (by norm_num : (3 : ℝ) < 4), h3]
  · rw [h]

/-- `|P(t)| ⩽ 6c·e^{−t}` for `t ⩾ 3`. -/
theorem abs_Pc_le {t : ℝ} (ht : 3 ≤ t) : |Pc t| ≤ 6 * cDecay * exp (-t) := by
  have ht0 : 0 < t := by linarith
  rw [Pc_of_ge (by linarith), abs_mul, abs_of_pos ht0]
  have h1 := abs_FF_sub_one_le_exp ht
  have h2 := abs_ff_sub_one_le_exp ht
  have h3 : |FF t - ff t| ≤ |FF t - 1| + |ff t - 1| := by
    rw [show FF t - ff t = (FF t - 1) - (ff t - 1) by ring]; exact abs_sub _ _
  calc t * |FF t - ff t| ≤ t * (cDecay * 3 * exp (-t) / t + cDecay * 3 * exp (-t) / t) :=
        mul_le_mul_of_nonneg_left (by linarith) ht0.le
    _ = 6 * cDecay * exp (-t) := by field_simp; ring

theorem abs_Lam_le {s : ℝ} (hs : 4 ≤ s) :
    |Lam s| ≤ 6 * cDecay * (s ^ 1 * exp (-s) + exp 1 * exp (-s)) := by
  have hc := cDecay_pos
  have hint : |∫ t in (s - 1)..s, Pc t| ≤ 6 * cDecay * exp (-(s - 1)) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := s - 1) (b := s)
      (C := 6 * cDecay * exp (-(s - 1))) (f := Pc) fun t ht => by
        rw [uIoc_of_le (by linarith)] at ht
        rw [Real.norm_eq_abs]
        refine (abs_Pc_le (by linarith [ht.1])).trans ?_
        have : exp (-t) ≤ exp (-(s - 1)) := exp_le_exp.mpr (by linarith [ht.1])
        nlinarith
    rw [Real.norm_eq_abs, show |s - (s - 1)| = 1 by norm_num, mul_one] at this
    exact this
  have hP := abs_Pc_le (by linarith : (3 : ℝ) ≤ s)
  have he : exp (-(s - 1)) = exp 1 * exp (-s) := by rw [← exp_add]; ring_nf
  unfold Lam
  rw [Phi_sub]
  have hes := exp_pos (-s)
  calc |(s - 1) * Pc s - ∫ t in (s - 1)..s, Pc t|
      ≤ |(s - 1) * Pc s| + |∫ t in (s - 1)..s, Pc t| := abs_sub _ _
    _ ≤ (s - 1) * (6 * cDecay * exp (-s)) + 6 * cDecay * exp (-(s - 1)) := by
        rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < s - 1)]
        exact add_le_add (mul_le_mul_of_nonneg_left hP (by linarith)) hint
    _ ≤ 6 * cDecay * (s ^ 1 * exp (-s) + exp 1 * exp (-s)) := by
        rw [he, pow_one]; nlinarith

theorem Lam_three_eq_zero : Lam 3 = 0 := by
  have hc := cDecay_pos
  have ht : Tendsto (fun s : ℝ => 6 * cDecay * (s ^ 1 * exp (-s) + exp 1 * exp (-s))) atTop
      (𝓝 0) := by
    simpa using ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).add
      (tendsto_exp_neg_atTop_nhds_zero.const_mul (exp 1))).const_mul (6 * cDecay)
  have hle : |Lam 3| ≤ 0 := ge_of_tendsto ht (eventually_atTop.mpr ⟨4, fun s hs => by
    rw [← Lam_const (by linarith : (3 : ℝ) ≤ s)]; exact abs_Lam_le hs⟩)
  exact abs_nonpos_iff.mp hle

/-- `𝔽(u − 1) = A/(u − 1)` for `2 ⩽ u ⩽ 4`. -/
theorem FF_sub_one_eq {u : ℝ} (h2 : 2 ≤ u) (h4 : u ≤ 4) : FF (u - 1) = Aconst / (u - 1) := by
  have := mul_FF_eq_Aconst (s := u - 1) (by linarith) (by linarith)
  rw [eq_div_iff (by linarith)]; linarith [mul_comm (u - 1) (FF (u - 1))]

theorem Pc_on_two_three {t : ℝ} (h2 : 2 ≤ t) (h3 : t ≤ 3) :
    Pc t = Aconst - 2 * ff 2 - Aconst * log (t - 1) := by
  rw [Pc_of_ge h2, mul_sub, mul_FF_eq_Aconst (by linarith) h3, mul_ff_eq_integral h2]
  have : ∫ u in (2 : ℝ)..t, FF (u - 1) = Aconst * log (t - 1) := by
    rw [intervalIntegral.integral_congr (g := fun u => Aconst * (u - 1)⁻¹) fun u hu => by
        rw [uIcc_of_le h2] at hu
        simp only [FF_sub_one_eq hu.1 (by linarith [hu.2]), div_eq_mul_inv],
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun u => u⁻¹),
      integral_inv_of_pos (by norm_num) (by linarith)]
    norm_num
  rw [this]; ring

theorem Lam_three_eq : Lam 3 = -2 * ff 2 := by
  unfold Lam
  rw [Phi_sub, show (3 : ℝ) - 1 = 2 by norm_num,
    Pc_on_two_three (by norm_num) le_rfl]
  have : ∫ t in (2 : ℝ)..3, Pc t = ∫ t in (2 : ℝ)..3, ((Aconst - 2 * ff 2) - Aconst * log (t - 1)) :=
    intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le (by norm_num)] at ht
      rw [Pc_on_two_three ht.1 ht.2]
  have hlog : ∫ t in (2 : ℝ)..3, log (t - 1) = 2 * log 2 - 1 := by
    rw [intervalIntegral.integral_comp_sub_right (fun t => log t), integral_log]; norm_num; ring
  have hint2 : IntervalIntegrable (fun t : ℝ => log (t - 1)) volume 2 3 := by
    apply ContinuousOn.intervalIntegrable
    exact ContinuousOn.log (by fun_prop) fun t ht => by
      rw [uIcc_of_le (by norm_num)] at ht
      exact (by linarith [ht.1] : (0 : ℝ) < t - 1).ne'
  rw [this, intervalIntegral.integral_sub intervalIntegrable_const (hint2.const_mul Aconst),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hlog, smul_eq_mul,
    show (3 : ℝ) - 1 = 2 by norm_num, show (3 : ℝ) - 2 = 1 by norm_num]
  ring

/-- **C4**: `𝕗(2) = 0`. -/
theorem ff_two_eq_zero : ff 2 = 0 := by
  have h := Lam_three_eq
  rw [Lam_three_eq_zero] at h
  linarith

/-- With **C4**, `s𝕗(s) = ∫_2^s 𝔽(t − 1) dt` for `s ⩾ 2`. -/
theorem mul_ff_eq_integral_of_two {s : ℝ} (hs : 2 ≤ s) :
    s * ff s = ∫ t in (2 : ℝ)..s, FF (t - 1) := by
  rw [mul_ff_eq_integral hs, ff_two_eq_zero]; ring

/-- With **C4**, `𝕗` is continuous on `(0, ∞)`. -/
theorem ff_continuousOn_Ioi : ContinuousOn ff (Ioi 0) := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  rcases lt_trichotomy x 2 with h | h | h
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    exact Filter.mem_of_superset (Iio_mem_nhds h) fun u (hu : u < 2) => (ff_of_lt hu).symm
  · subst h
    refine continuousAt_iff_continuous_left_right.mpr ⟨?_, ?_⟩
    · refine (continuousWithinAt_const (b := (0 : ℝ))).congr (fun u (hu : u ≤ 2) => ?_) ?_
      · rcases hu.lt_or_eq with hu | hu
        · exact ff_of_lt hu
        · rw [hu, ff_two_eq_zero]
      · exact ff_two_eq_zero
    · exact ff_continuousOn 2 (show (2 : ℝ) ≤ 2 from le_rfl)
  · exact (ff_continuousOn x (show (2 : ℝ) ≤ x from h.le)).continuousAt (Ici_mem_nhds h)

end LinearSieveFF

end PsiQ2
