import PsiQ2.SophieGermain.LowerBound.LinearSieveFF
import PsiQ2.SophieGermain.LowerBound.ChenMargin
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# The linear sieve, part 4: the constant `A = 2e^γ` (Brief 80)

**Unconditional file.** This is Stage C, nodes C5–C6, of the proof of
`linearSieve_obligation` (blueprint §34.2 of `docs/sg_character_large_sieve.md`; the
record is §37). No obligation changes status, and the linear sieve is not yet proved.

With `Ein(x) = ∫_0^x (1 − e^{−t})/t dt`, `φ = exp(−Ein)` and
`q(s) = ∫_0^∞ e^{−sx}φ(x) dx`, the file proves, each passage separately (§37.1, J1–J15):

* **Deliverable 1** (J1–J4, J6): `Ein`, `φ`, the integrability of `e^{−sx}φ` and
  `x e^{−sx}φ`, the derivative of `q`, and `1/(s + 1) ⩽ q(s) ⩽ 1/s`.
* **Deliverable 2** (J5, J12, J13): `s q′(s) = −q(s + 1)`, `q(1) = lim X φ(X)`, and
  `Ein(x) − log x = −e^{−x} log x − ∫_0^x log t·e^{−t} dt`, with every boundary limit
  its own lemma.
* **Deliverable 3** (J14, J15): `Ein(x) − log x → γ` and `q(1) = e^{−γ}`.
* **Deliverable 4** (J7–J11): the adjoint `⟨P, q⟩` with `P = 𝔽 + 𝕗` is constant on
  `[2, ∞)`, equal to `A q(1)` at `2` and to `2` at infinity, so `A = 2e^γ`.
* **Deliverable 5**: `𝔽 = 2e^γ F₀` on `[1, 5]` and `𝕗 = 2e^γ f₀` on `[2, 6]`, for the
  closed forms of `ChenMargin.lean`.

The derivation is the builder's (Brief 77, node C5), not a citation.
-/

namespace PsiQ2

open Real MeasureTheory Set intervalIntegral Filter Topology

namespace LinearSieveConst

open LinearSieveFn LinearSieveFF

/-! ### Deliverable 1. J1: `Ein` -/

theorem hasDerivAt_one_sub_exp_neg (t : ℝ) :
    HasDerivAt (fun t => 1 - exp (-t)) (exp (-t)) t := by
  have := ((hasDerivAt_neg t).exp).const_sub 1
  simpa using this

/-- The integrand `(1 − e^{−t})/t` of `Ein`, extended by `1` at `0`, as a difference slope. -/
noncomputable def einInt : ℝ → ℝ := dslope (fun t => 1 - exp (-t)) 0

theorem einInt_of_ne {t : ℝ} (ht : t ≠ 0) : einInt t = (1 - exp (-t)) / t := by
  unfold einInt
  rw [dslope_of_ne _ ht, slope_def_field]
  simp

theorem einInt_zero : einInt 0 = 1 := by
  unfold einInt
  rw [dslope_same, (hasDerivAt_one_sub_exp_neg 0).deriv]
  simp

theorem einInt_continuous : Continuous einInt := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases eq_or_ne t 0 with h | h
  · subst h
    exact continuousAt_dslope_same.mpr (hasDerivAt_one_sub_exp_neg 0).differentiableAt
  · exact (continuousAt_dslope_of_ne h).mpr (by fun_prop)

theorem mul_einInt (t : ℝ) : t * einInt t = 1 - exp (-t) := by
  rcases eq_or_ne t 0 with h | h
  · subst h; simp
  · rw [einInt_of_ne h]; field_simp

theorem one_sub_exp_neg_le (t : ℝ) : 1 - exp (-t) ≤ t := by
  linarith [add_one_le_exp (-t)]

theorem one_sub_exp_neg_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ 1 - exp (-t) := by
  have : exp (-t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  linarith

theorem einInt_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ einInt t := by
  rcases ht.lt_or_eq with h | h
  · rw [einInt_of_ne h.ne']; exact div_nonneg (one_sub_exp_neg_nonneg ht) h.le
  · rw [← h, einInt_zero]; norm_num

theorem einInt_le_one {t : ℝ} (ht : 0 ≤ t) : einInt t ≤ 1 := by
  rcases ht.lt_or_eq with h | h
  · rw [einInt_of_ne h.ne', div_le_one h]; exact one_sub_exp_neg_le t
  · rw [← h, einInt_zero]

/-- `Ein(x) = ∫_0^x (1 − e^{−t})/t dt`. -/
noncomputable def Ein (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, einInt t

/-- **J1**: `Ein` is differentiable everywhere, with `Ein′ = (1 − e^{−x})/x` (`1` at `0`). -/
theorem Ein_hasDerivAt (x : ℝ) : HasDerivAt Ein (einInt x) x :=
  (einInt_continuous.integral_hasStrictDerivAt 0 x).hasDerivAt

/-- **J1**: `Ein` is continuous. -/
theorem Ein_continuous : Continuous Ein :=
  continuous_iff_continuousAt.mpr fun x => (Ein_hasDerivAt x).continuousAt

theorem Ein_zero : Ein 0 = 0 := by simp [Ein]

/-- **J2**: `0 ⩽ Ein(x)` for `x ⩾ 0`. -/
theorem Ein_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Ein x :=
  intervalIntegral.integral_nonneg hx fun _ ht => einInt_nonneg ht.1

/-- **J2**: `Ein(x) ⩽ x` for `x ⩾ 0`. -/
theorem Ein_le {x : ℝ} (hx : 0 ≤ x) : Ein x ≤ x := by
  have := intervalIntegral.integral_mono_on (μ := volume) hx
    (einInt_continuous.intervalIntegrable 0 x) intervalIntegrable_const fun _ ht => einInt_le_one ht.1
  simpa [Ein] using this

/-! ### Deliverable 1. J2: `φ = exp(−Ein)` -/

/-- `φ(x) = exp(−Ein(x))`. -/
noncomputable def phiE (x : ℝ) : ℝ := exp (-Ein x)

theorem phiE_pos (x : ℝ) : 0 < phiE x := exp_pos _

/-- **J2**: `φ(x) ⩽ 1` for `x ⩾ 0`. -/
theorem phiE_le_one {x : ℝ} (hx : 0 ≤ x) : phiE x ≤ 1 :=
  exp_le_one_iff.mpr (by linarith [Ein_nonneg hx])

/-- **J2**: `e^{−x} ⩽ φ(x)` for `x ⩾ 0`. -/
theorem exp_neg_le_phiE {x : ℝ} (hx : 0 ≤ x) : exp (-x) ≤ phiE x :=
  exp_le_exp.mpr (by linarith [Ein_le hx])

/-- **J2**: `φ(0) = 1`. -/
theorem phiE_zero : phiE 0 = 1 := by simp [phiE, Ein_zero]

/-- **J2**: `φ` is continuous. -/
theorem phiE_continuous : Continuous phiE := continuous_exp.comp Ein_continuous.neg

theorem phiE_hasDerivAt (x : ℝ) : HasDerivAt phiE (phiE x * -einInt x) x :=
  (Ein_hasDerivAt x).neg.exp

/-- `(xφ(x))′ = e^{−x}φ(x)`, from `x·(1 − e^{−x})/x = 1 − e^{−x}`. -/
theorem hasDerivAt_mul_phiE (x : ℝ) :
    HasDerivAt (fun y => y * phiE y) (exp (-x) * phiE x) x := by
  have h := (hasDerivAt_id' x).mul (phiE_hasDerivAt x)
  have e : 1 * phiE x + x * (phiE x * -einInt x) = exp (-x) * phiE x := by
    rw [show x * (phiE x * -einInt x) = -phiE x * (x * einInt x) by ring, mul_einInt]
    ring
  rw [e] at h
  exact h

/-! ### Deliverable 1. J3: integrability -/

theorem mul_exp_neg_mul_le {s x : ℝ} (hs : 0 < s) :
    x * exp (-s * x) ≤ 2 / s * exp (-(s / 2) * x) := by
  have h1 : s * x / 2 ≤ exp (s * x / 2) := by linarith [add_one_le_exp (s * x / 2)]
  have h2 : exp (-s * x) = exp (-(s / 2) * x) * exp (-(s * x / 2)) := by
    rw [← exp_add]; ring_nf
  have h3 : exp (s * x / 2) * exp (-(s * x / 2)) = 1 := by rw [← exp_add]; simp
  have h4 : x = 2 / s * (s * x / 2) := by field_simp
  calc x * exp (-s * x) = exp (-(s / 2) * x) * (2 / s * (s * x / 2) * exp (-(s * x / 2))) := by
        rw [h2]; nth_rw 1 [h4]; ring
    _ ≤ exp (-(s / 2) * x) * (2 / s * exp (s * x / 2) * exp (-(s * x / 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1 (by positivity)) (exp_pos _).le) (exp_pos _).le
    _ = 2 / s * exp (-(s / 2) * x) := by rw [mul_assoc (2 / s), h3]; ring

/-- **J3**: `x e^{−sx}` is integrable on `(0, ∞)` for `s > 0`. -/
theorem integrableOn_mul_exp_neg_mul {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x => x * exp (-s * x)) (Ioi 0) := by
  refine ((exp_neg_integrableOn_Ioi 0 (half_pos hs)).const_mul (2 / s)).mono' ?_ ?_
  · exact (continuous_id.mul (by fun_prop : Continuous fun x : ℝ => exp (-s * x))).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : 0 < x) => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx.le (exp_pos _).le)]
    exact mul_exp_neg_mul_le hs

/-- **J3**: `e^{−sx}φ(x)` is integrable on `(0, ∞)` for `s > 0`. -/
theorem integrableOn_qInt {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x => exp (-s * x) * phiE x) (Ioi 0) := by
  refine (exp_neg_integrableOn_Ioi 0 hs).mono' ?_ ?_
  · exact ((by fun_prop : Continuous fun x : ℝ => exp (-s * x)).mul
      phiE_continuous).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : 0 < x) => ?_
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (exp_pos _) (phiE_pos x))]
    exact mul_le_of_le_one_right (exp_pos _).le (phiE_le_one hx.le)

/-- **J3**: `x e^{−sx}φ(x)` is integrable on `(0, ∞)` for `s > 0`. -/
theorem integrableOn_qDerivInt {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x => x * exp (-s * x) * phiE x) (Ioi 0) := by
  refine (integrableOn_mul_exp_neg_mul hs).mono' ?_ ?_
  · exact ((continuous_id.mul (by fun_prop : Continuous fun x : ℝ => exp (-s * x))).mul
      phiE_continuous).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : 0 < x) => ?_
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (mul_pos hx (exp_pos _)) (phiE_pos x))]
    exact mul_le_of_le_one_right (mul_pos hx (exp_pos _)).le (phiE_le_one hx.le)

/-! ### Deliverable 1. J4, J6: `q` -/

/-- `q(s) = ∫_0^∞ e^{−sx}φ(x) dx`. -/
noncomputable def qfun (s : ℝ) : ℝ := ∫ x in Ioi 0, exp (-s * x) * phiE x

/-- **J4**: `q` is differentiable at every `s > 0`, with `q′(s) = −∫_0^∞ x e^{−sx}φ(x) dx`
(differentiation under the integral, dominated by `x e^{−(s/2)x}`). -/
theorem qfun_hasDerivAt {s : ℝ} (hs : 0 < s) :
    HasDerivAt qfun (∫ x in Ioi 0, -(x * exp (-s * x) * phiE x)) s := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun t x => exp (-t * x) * phiE x) (F' := fun t x => -(x * exp (-t * x) * phiE x))
    (bound := fun x => x * exp (-(s / 2) * x))
    (Ioo_mem_nhds (half_lt_self hs) (lt_add_one s)) ?_ (integrableOn_qInt hs) ?_ ?_
    (integrableOn_mul_exp_neg_mul (half_pos hs)) ?_).2
  · exact Eventually.of_forall fun t =>
      ((by fun_prop : Continuous fun x : ℝ => exp (-t * x)).mul phiE_continuous).aestronglyMeasurable
  · exact ((continuous_id.mul (by fun_prop : Continuous fun x : ℝ => exp (-s * x))).mul
      phiE_continuous).neg.aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : 0 < x) t ht => ?_
    rw [norm_neg, Real.norm_eq_abs, abs_of_pos (mul_pos (mul_pos hx (exp_pos _)) (phiE_pos x))]
    calc x * exp (-t * x) * phiE x ≤ x * exp (-t * x) :=
          mul_le_of_le_one_right (mul_pos hx (exp_pos _)).le (phiE_le_one hx.le)
      _ ≤ x * exp (-(s / 2) * x) :=
          mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [ht.1])) hx.le
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x _ t _ => ?_
    have := (((hasDerivAt_neg t).mul_const x).exp).mul_const (phiE x)
    convert this using 1
    ring

/-- **J6**: `q(s) ⩽ 1/s`. -/
theorem qfun_le {s : ℝ} (hs : 0 < s) : qfun s ≤ 1 / s := by
  calc qfun s ≤ ∫ x in Ioi 0, exp (-s * x) :=
        setIntegral_mono_on (integrableOn_qInt hs) (exp_neg_integrableOn_Ioi 0 hs)
          measurableSet_Ioi fun x (hx : 0 < x) =>
            mul_le_of_le_one_right (exp_pos _).le (phiE_le_one hx.le)
    _ = 1 / s := by
        rw [integral_exp_mul_Ioi (by linarith : -s < 0), mul_zero, exp_zero, neg_div_neg_eq]

/-- **J6**: `1/(s + 1) ⩽ q(s)`, from `e^{−x} ⩽ φ(x)`. -/
theorem le_qfun {s : ℝ} (hs : 0 < s) : 1 / (s + 1) ≤ qfun s := by
  have hs1 : 0 < s + 1 := by linarith
  calc 1 / (s + 1) = ∫ x in Ioi 0, exp (-(s + 1) * x) := by
        rw [integral_exp_mul_Ioi (by linarith : -(s + 1) < 0), mul_zero, exp_zero,
          neg_div_neg_eq]
    _ ≤ qfun s :=
        setIntegral_mono_on (exp_neg_integrableOn_Ioi 0 hs1) (integrableOn_qInt hs)
          measurableSet_Ioi fun x (hx : 0 < x) => by
            rw [show -(s + 1) * x = -s * x + -x by ring, exp_add]
            exact mul_le_mul_of_nonneg_left (exp_neg_le_phiE hx.le) (exp_pos _).le

/-- **J6**: `0 < q(s)`. -/
theorem qfun_pos {s : ℝ} (hs : 0 < s) : 0 < qfun s :=
  lt_of_lt_of_le (by positivity) (le_qfun hs)

/-- **J6**: `q` is continuous on `(0, ∞)`. -/
theorem qfun_continuousOn : ContinuousOn qfun (Ioi 0) :=
  fun _ hs => (qfun_hasDerivAt hs).continuousAt.continuousWithinAt

/-! ### Deliverable 2. J5: `s q′(s) = −q(s + 1)` -/

/-- **J5**, the boundary at `0`: `e^{−sx}·xφ(x) → 0` as `x → 0⁺`. -/
theorem boundary_zero (s : ℝ) :
    Tendsto (fun x => exp (-s * x) * (x * phiE x)) (𝓝[>] 0) (𝓝 0) := by
  have h : Continuous fun x => exp (-s * x) * (x * phiE x) :=
    (by fun_prop : Continuous fun x : ℝ => exp (-s * x)).mul (continuous_id.mul phiE_continuous)
  have := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simpa using this

/-- `x e^{−sx} → 0` as `x → ∞`, for `s > 0`. -/
theorem tendsto_mul_exp_neg_mul_atTop {s : ℝ} (hs : 0 < s) :
    Tendsto (fun x => x * exp (-s * x)) atTop (𝓝 0) := by
  have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.const_mul_atTop hs)).div_const s
  rw [zero_div] at h
  refine h.congr fun x => ?_
  simp only [Function.comp, id, pow_one]
  rw [neg_mul]
  field_simp

/-- **J5**, the boundary at infinity: `e^{−sx}·xφ(x) → 0` as `x → ∞`, for `s > 0`. -/
theorem boundary_atTop {s : ℝ} (hs : 0 < s) :
    Tendsto (fun x => exp (-s * x) * (x * phiE x)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_mul_exp_neg_mul_atTop hs) ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with x hx
    exact mul_nonneg (exp_pos _).le (mul_nonneg hx (phiE_pos x).le)
  · filter_upwards [eventually_ge_atTop 0] with x hx
    calc exp (-s * x) * (x * phiE x) = x * exp (-s * x) * phiE x := by ring
      _ ≤ x * exp (-s * x) :=
          mul_le_of_le_one_right (mul_nonneg hx (exp_pos _).le) (phiE_le_one hx)

/-- Integration by parts on `(0, ∞)`: `q(s + 1) = s ∫_0^∞ x e^{−sx}φ(x) dx`. -/
theorem qfun_succ_eq {s : ℝ} (hs : 0 < s) :
    qfun (s + 1) = s * ∫ x in Ioi 0, x * exp (-s * x) * phiE x := by
  have hu : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun x => exp (-s * x)) (-s * exp (-s * x)) x :=
    fun x _ => by
      have := ((hasDerivAt_id' x).const_mul (-s)).exp
      convert this using 1; ring
  have hv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun x => x * phiE x) (exp (-x) * phiE x) x :=
    fun x _ => hasDerivAt_mul_phiE x
  have huv : IntegrableOn ((fun x => exp (-s * x)) * fun x => exp (-x) * phiE x) (Ioi 0) :=
    (integrableOn_qInt (by linarith : 0 < s + 1)).congr_fun (fun x _ => by
      simp only [Pi.mul_apply]
      rw [← mul_assoc, ← exp_add]; ring_nf) measurableSet_Ioi
  have hu'v : IntegrableOn ((fun x => -s * exp (-s * x)) * fun x => x * phiE x) (Ioi 0) :=
    IntegrableOn.congr_fun (Integrable.const_mul (integrableOn_qDerivInt hs) (-s)) (fun x _ => by
      simp only [Pi.mul_apply]; ring) measurableSet_Ioi
  have h := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv hu'v (boundary_zero s)
    (boundary_atTop hs)
  have e1 : ∫ x in Ioi 0, exp (-s * x) * (exp (-x) * phiE x) = qfun (s + 1) := by
    unfold qfun
    congr 1; ext x
    rw [← mul_assoc, ← exp_add]; ring_nf
  have e2 : ∫ x in Ioi 0, -s * exp (-s * x) * (x * phiE x) =
      -s * ∫ x in Ioi 0, x * exp (-s * x) * phiE x := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1; ext x; ring
  rw [e1, e2] at h
  linarith

/-- **J5**, the derivative in closed form: `q′(s) = −q(s + 1)/s`. -/
theorem qfun_hasDerivAt_succ {s : ℝ} (hs : 0 < s) :
    HasDerivAt qfun (-qfun (s + 1) / s) s := by
  have h := qfun_hasDerivAt hs
  rw [MeasureTheory.integral_neg] at h
  convert h using 1
  rw [qfun_succ_eq hs]; field_simp

/-- **J5**: `s q′(s) = −q(s + 1)` for `s > 0`. -/
theorem mul_deriv_qfun {s : ℝ} (hs : 0 < s) : s * deriv qfun s = -qfun (s + 1) := by
  rw [(qfun_hasDerivAt_succ hs).deriv]; field_simp

/-! ### Deliverable 2. J12: `q(1) = lim X φ(X)` -/

/-- **J12**, the FTC on `[0, X]`: `∫_0^X e^{−x}φ(x) dx = Xφ(X)`. -/
theorem integral_exp_neg_mul_phiE (X : ℝ) :
    ∫ x in (0 : ℝ)..X, exp (-x) * phiE x = X * phiE X := by
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_mul_phiE x)
    (((by fun_prop : Continuous fun x : ℝ => exp (-x)).mul phiE_continuous).intervalIntegrable _ _)]
  simp

/-- **J12**, the passage `X → ∞`: `Xφ(X) → q(1)`. -/
theorem tendsto_mul_phiE_qfun_one :
    Tendsto (fun X => X * phiE X) atTop (𝓝 (qfun 1)) := by
  have h := intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_qInt one_pos) tendsto_id
  refine h.congr fun X => ?_
  simp only [id, neg_mul, one_mul]
  exact integral_exp_neg_mul_phiE X

/-! ### Deliverable 2. J13: `Ein(x) − log x` by parts -/

/-- Integration by parts on `[δ, x]`, `0 < δ ⩽ x`. -/
theorem integral_einInt_by_parts {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) :
    ∫ t in δ..x, einInt t =
      (1 - exp (-x)) * log x - (1 - exp (-δ)) * log δ - ∫ t in δ..x, log t * exp (-t) := by
  have hpos : ∀ t ∈ uIcc δ x, 0 < t := fun t ht => by
    rw [uIcc_of_le hx] at ht; linarith [ht.1]
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := δ) (b := x)
    (u := fun t => 1 - exp (-t)) (u' := fun t => exp (-t)) (v := log) (v' := fun t => t⁻¹)
    (fun t _ => hasDerivAt_one_sub_exp_neg t)
    (fun t ht => hasDerivAt_log (hpos t ht).ne')
    ((by fun_prop : Continuous fun t : ℝ => exp (-t)).intervalIntegrable _ _)
    (ContinuousOn.intervalIntegrable (continuousOn_inv₀.mono fun t ht => (hpos t ht).ne'))
  have e1 : ∫ t in δ..x, einInt t = ∫ t in δ..x, (1 - exp (-t)) * t⁻¹ :=
    intervalIntegral.integral_congr fun t ht => by
      rw [einInt_of_ne (hpos t ht).ne', div_eq_mul_inv]
  have e2 : ∫ t in δ..x, exp (-t) * log t = ∫ t in δ..x, log t * exp (-t) :=
    intervalIntegral.integral_congr fun t _ => mul_comm _ _
  rw [e1, h, e2]

/-- **J13**, the boundary at `0⁺`: `(1 − e^{−δ}) log δ → 0`. -/
theorem boundary_log_zero :
    Tendsto (fun δ => (1 - exp (-δ)) * log δ) (𝓝[>] 0) (𝓝 0) := by
  have hm : Tendsto (fun δ : ℝ => |δ * log δ|) (𝓝[>] 0) (𝓝 0) := by
    have := ((continuous_mul_log.tendsto 0).abs).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  refine squeeze_zero_norm' ?_ hm
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (one_sub_exp_neg_nonneg hδ.le),
    abs_of_pos hδ]
  exact mul_le_mul_of_nonneg_right (one_sub_exp_neg_le δ) (abs_nonneg _)

theorem intervalIntegrable_log_mul_exp_neg (a b : ℝ) :
    IntervalIntegrable (fun t => log t * exp (-t)) volume a b :=
  intervalIntegrable_log'.mul_continuousOn (by fun_prop)

/-- **J13**: `Ein(x) − log x = −e^{−x} log x − ∫_0^x log t·e^{−t} dt` for `x > 0`. -/
theorem Ein_sub_log_eq {x : ℝ} (hx : 0 < x) :
    Ein x - log x = -(exp (-x) * log x) - ∫ t in (0 : ℝ)..x, log t * exp (-t) := by
  have hcont := intervalIntegral.continuous_primitive intervalIntegrable_log_mul_exp_neg 0
  -- the left side as a function of `δ`
  have hL : Tendsto (fun δ => ∫ t in δ..x, einInt t) (𝓝[>] 0) (𝓝 (Ein x)) := by
    have : Tendsto (fun δ => Ein x - Ein δ) (𝓝[>] 0) (𝓝 (Ein x - Ein 0)) :=
      ((tendsto_const_nhds.sub (Ein_continuous.tendsto 0))).mono_left nhdsWithin_le_nhds
    rw [Ein_zero, sub_zero] at this
    refine this.congr fun δ => ?_
    exact (intervalIntegral.integral_interval_sub_left (einInt_continuous.intervalIntegrable 0 x)
      (einInt_continuous.intervalIntegrable 0 δ))
  -- the right side as a function of `δ`
  have hR : Tendsto (fun δ => (1 - exp (-x)) * log x - (1 - exp (-δ)) * log δ -
      ∫ t in δ..x, log t * exp (-t)) (𝓝[>] 0)
      (𝓝 ((1 - exp (-x)) * log x - 0 - ((∫ t in (0 : ℝ)..x, log t * exp (-t)) - 0))) := by
    refine (tendsto_const_nhds.sub boundary_log_zero).sub ?_
    have h0 : Tendsto (fun δ => ∫ t in (0 : ℝ)..δ, log t * exp (-t)) (𝓝[>] 0) (𝓝 0) := by
      have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    refine (tendsto_const_nhds.sub h0).congr fun δ => ?_
    exact intervalIntegral.integral_interval_sub_left (intervalIntegrable_log_mul_exp_neg 0 x)
      (intervalIntegrable_log_mul_exp_neg 0 δ)
  have hEq : (fun δ => ∫ t in δ..x, einInt t) =ᶠ[𝓝[>] 0] fun δ =>
      (1 - exp (-x)) * log x - (1 - exp (-δ)) * log δ - ∫ t in δ..x, log t * exp (-t) := by
    filter_upwards [Ioo_mem_nhdsGT hx] with δ hδ
    exact integral_einInt_by_parts hδ.1 hδ.2.le
  have := tendsto_nhds_unique (hL.congr' hEq) hR
  rw [this]; ring

/-! ### Deliverable 3. J14, J15: Euler's constant -/

/-- `log t·e^{−t}` is integrable on `(0, ∞)`: on `(0, 1]` as `log` times a bounded
continuous function, on `(1, ∞)` dominated by `t e^{−t}`. -/
theorem integrableOn_log_mul_exp_neg : IntegrableOn (fun t => log t * exp (-t)) (Ioi 0) := by
  have h1 : IntegrableOn (fun t => log t * exp (-t)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_log_mul_exp_neg 0 1)
  have h2 : IntegrableOn (fun t => log t * exp (-t)) (Ioi 1) := by
    refine ((integrableOn_mul_exp_neg_mul one_pos).mono_set
      (Ioi_subset_Ioi zero_le_one)).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      have hsub : Ioi (1 : ℝ) ⊆ {0}ᶜ := fun t (ht : 1 < t) => by
        simp only [mem_compl_iff, mem_singleton_iff]; linarith
      exact (continuousOn_log.mono hsub).mul (by fun_prop)
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 1 < t) => ?_
      have hl : 0 ≤ log t := log_nonneg ht.le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hl (exp_pos _).le), neg_mul, one_mul]
      exact mul_le_mul_of_nonneg_right ((log_le_sub_one_of_pos (by linarith)).trans
        (by linarith)) (exp_pos _).le
  have := h1.union h2
  rwa [Ioc_union_Ioi_eq_Ioi zero_le_one] at this

/-- `e^{−x} log x → 0` as `x → ∞`. -/
theorem tendsto_exp_neg_mul_log : Tendsto (fun x => exp (-x) * log x) atTop (𝓝 0) := by
  have hx := tendsto_mul_exp_neg_mul_atTop one_pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hx ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with x hx1
    exact mul_nonneg (exp_pos _).le (log_nonneg hx1)
  · filter_upwards [eventually_ge_atTop 1] with x hx1
    rw [neg_mul, one_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((log_le_sub_one_of_pos (by linarith)).trans
      (by linarith)) (exp_pos _).le

/-- **J14**: `Ein(x) − log x → γ`, through J13 and
`γ = −∫_0^∞ log t·e^{−t} dt` (`Real.eulerMascheroniConstant_eq_neg_integral_log`). -/
theorem tendsto_Ein_sub_log :
    Tendsto (fun x => Ein x - log x) atTop (𝓝 eulerMascheroniConstant) := by
  have hI := intervalIntegral_tendsto_integral_Ioi 0 integrableOn_log_mul_exp_neg tendsto_id
  have h := (tendsto_exp_neg_mul_log.neg).sub hI
  rw [neg_zero, zero_sub, ← eulerMascheroniConstant_eq_neg_integral_log] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [id]
  rw [Ein_sub_log_eq hx]

/-- **J15**: `Xφ(X) → e^{−γ}`, from `Xφ(X) = exp(−(Ein X − log X))`. -/
theorem tendsto_mul_phiE_exp :
    Tendsto (fun X => X * phiE X) atTop (𝓝 (exp (-eulerMascheroniConstant))) := by
  have h := (continuous_exp.tendsto _).comp tendsto_Ein_sub_log.neg
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with X hX
  simp only [Function.comp, phiE]
  rw [neg_sub, sub_eq_add_neg, exp_add, exp_log hX]

/-- **J15**: `q(1) = e^{−γ}`. -/
theorem qfun_one_eq : qfun 1 = exp (-eulerMascheroniConstant) :=
  tendsto_nhds_unique tendsto_mul_phiE_qfun_one tendsto_mul_phiE_exp

end LinearSieveConst

end PsiQ2
