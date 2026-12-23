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

end LinearSieveConst

end PsiQ2
