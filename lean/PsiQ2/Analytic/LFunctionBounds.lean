import PsiQ2.Analytic.PerronDirichlet
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.MeanValue

/-!
# `L(s, χ)` on `Re s > 0` by partial summation, and uniform upper bounds (Brief 85)

Stage B of `docs/siegel_walfisz_plan.md`, items B1 (upper bounds). No functional equation and no
Gamma factor: everything on `Re s > 0` comes from partial summation against the trivial bound
`‖Σ_{n ⩽ m} χ(n)‖ ⩽ q` for a non-principal character `χ` mod `q`.

* `charSum_norm_le`: the character-sum bound (constant `q`).
* `Lps`: the discrete Abel form `Σ_{n ⩾ 1} S_χ(n)(n^{-s} − (n+1)^{-s})`, written with the index
  shifted by one; `differentiableOn_Lps`: it is complex-differentiable on `Re s > 0`.
* `LFunction_eq_Lps`: for non-principal `χ` mod `q ⩾ 1` and `Re s > 0`, mathlib's
  `DirichletCharacter.LFunction χ s` equals `Lps χ s` (equal to the Dirichlet series on
  `Re s > 1`, then uniqueness of analytic continuation on the half-plane).
* `LFunction_norm_le_nonprincipal`, `sub_one_mul_riemannZeta_norm_le`,
  `sub_one_mul_LFunction_one_norm_le`: the uniform upper bounds on `Re s ⩾ σ₀ > 0`.

Mathlib's `LSeries f s` is a `tsum`, which is `0` off the half-plane of absolute convergence;
no statement on `Re s ⩽ 1` below is phrased with `LSeries`.

Everything here is unconditional complex analysis of explicit functions. Nothing about the
distribution of primes follows from it by itself; it formalises textbook material.
-/

namespace PsiQ2

open Complex Filter Topology

/-! ### The character-sum bound -/

/-- `S_χ(m) = Σ_{1 ⩽ n ⩽ m} χ(n)`. -/
noncomputable def charSum {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 m, χ n

theorem charSum_zero {q : ℕ} (χ : DirichletCharacter ℂ q) : charSum χ 0 = 0 := by
  simp [charSum]

theorem charSum_succ {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) :
    charSum χ (m + 1) = charSum χ m + χ (m + 1 : ℕ) := by
  unfold charSum
  rw [Finset.sum_Icc_succ_top (by omega)]

/-- A sum over `q` consecutive integers is a sum over `ZMod q`. -/
theorem lb_sum_range_consecutive {q : ℕ} [NeZero q] (f : ZMod q → ℂ) (c : ℕ) :
    ∑ i ∈ Finset.range q, f ((c + i : ℕ) : ZMod q) = ∑ a, f a := by
  have hinj : Set.InjOn (fun i : ℕ => ((c + i : ℕ) : ZMod q)) (Finset.range q) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    have h := (ZMod.natCast_eq_natCast_iff' (c + i) (c + j) q).mp hij
    have h2 : i ≡ j [MOD q] := Nat.ModEq.add_left_cancel' c h
    rw [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h2
    exact h2
  have himg : (Finset.range q).image (fun i : ℕ => ((c + i : ℕ) : ZMod q)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hinj, Finset.card_range, ZMod.card]
  rw [← himg, Finset.sum_image hinj]

/-- Adding `q` to the length does not change a non-principal character sum. -/
theorem charSum_add_modulus {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (m : ℕ) : charSum χ (m + q) = charSum χ m := by
  have key : ∀ k : ℕ, k ≤ q → charSum χ (m + k) =
      charSum χ m + ∑ i ∈ Finset.range k, χ ((m + 1 + i : ℕ) : ZMod q) := by
    intro k _
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc, charSum_succ, ih (by omega), Finset.sum_range_succ]
      have : (m + k + 1 : ℕ) = m + 1 + k := by omega
      rw [this]; ring
  rw [key q le_rfl, lb_sum_range_consecutive (fun a => χ a) (m + 1),
    MulChar.sum_eq_zero_of_ne_one hχ, add_zero]

/-- **The character-sum bound.** For a non-principal character `χ` mod `q`,
`‖Σ_{1 ⩽ n ⩽ m} χ(n)‖ ⩽ q` for every `m`. (The constant is `q`, not `φ(q)`.) -/
theorem charSum_norm_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (m : ℕ) : ‖charSum χ m‖ ≤ q := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hper : ∀ k r : ℕ, charSum χ (r + q * k) = charSum χ r := by
    intro k r
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← add_assoc, charSum_add_modulus hχ, ih]
  have hm : m = m % q + q * (m / q) := (Nat.mod_add_div m q).symm
  rw [hm, hper]
  have hr : m % q < q := Nat.mod_lt m hq
  calc ‖charSum χ (m % q)‖ ≤ ∑ n ∈ Finset.Icc 1 (m % q), ‖χ (n : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 (m % q), (1 : ℝ) :=
        Finset.sum_le_sum fun n _ => DirichletCharacter.norm_le_one χ _
    _ = (m % q : ℕ) := by simp
    _ ≤ q := by exact_mod_cast hr.le

/-- The character-sum bound at a real length: `‖Σ_{1 ⩽ n ⩽ y} χ(n)‖ ⩽ q`. -/
theorem charSum_real_norm_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (y : ℝ) : ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, χ n‖ ≤ q :=
  charSum_norm_le hχ ⌊y⌋₊

/-! ### Termwise bounds by the mean value theorem -/

/-- The derivative of `t ↦ t^c` at `t > 0`. -/
theorem lb_hasDerivAt_cpow (c : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ c) (c * (t : ℂ) ^ (c - 1)) t := by
  have hs : (t : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr ht
  exact (hasStrictDerivAt_cpow_const hs).hasDerivAt.comp_ofReal

/-- `‖t^{-z} − n^{-z}‖ ⩽ ‖z‖(t − n) n^{-Re z − 1}` for `0 < n ⩽ t` and `Re z ⩾ −1`. -/
theorem lb_cpow_neg_sub_le (z : ℂ) (hz : -1 ≤ z.re) {n t : ℝ} (hn : 0 < n) (hnt : n ≤ t) :
    ‖(t : ℂ) ^ (-z) - (n : ℂ) ^ (-z)‖ ≤ ‖z‖ * n ^ (-z.re - 1) * (t - n) := by
  have hderiv : ∀ x ∈ Set.Icc n t, HasDerivWithinAt (fun y : ℝ => (y : ℂ) ^ (-z))
      ((-z) * (x : ℂ) ^ (-z - 1)) (Set.Icc n t) x := fun x hx =>
    (lb_hasDerivAt_cpow (-z) (lt_of_lt_of_le hn hx.1)).hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Ico n t, ‖(-z) * (x : ℂ) ^ (-z - 1)‖ ≤ ‖z‖ * n ^ (-z.re - 1) := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hn hx.1
    rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos hx0]
    have hre : (-z - 1).re = -z.re - 1 := by simp
    rw [hre]
    have : x ^ (-z.re - 1) ≤ n ^ (-z.re - 1) :=
      Real.rpow_le_rpow_of_nonpos hn hx.1 (by linarith)
    exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
  exact norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound t ⟨hnt, le_rfl⟩

/-- `‖(m+1)^{-s} − (m+2)^{-s}‖ ⩽ ‖s‖ (m+1)^{-σ-1}` for `σ ⩾ −1`. -/
theorem lb_cpow_step_le (s : ℂ) (hs : -1 ≤ s.re) (m : ℕ) :
    ‖((m : ℂ) + 1) ^ (-s) - ((m : ℂ) + 2) ^ (-s)‖ ≤ ‖s‖ * ((m : ℝ) + 1) ^ (-s.re - 1) := by
  have h := lb_cpow_neg_sub_le s hs (n := (m : ℝ) + 1) (t := (m : ℝ) + 2) (by positivity)
    (by linarith)
  rw [norm_sub_rev] at h
  push_cast at h
  have e : ((m : ℝ) + 2 - ((m : ℝ) + 1)) = 1 := by ring
  rw [e, mul_one] at h
  exact h

/-! ### Sums of `(m+1)^{-1-η}` -/

theorem lb_sum_range_shift (f : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ Finset.range N, f (m + 1) = ∑ n ∈ Finset.Icc 1 N, f n := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]

theorem lb_summable_rpow (η : ℝ) (hη : 0 < η) :
    Summable (fun m : ℕ => ((m : ℝ) + 1) ^ (-η - 1)) := by
  have h : Summable (fun n : ℕ => (n : ℝ) ^ (-η - 1)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have h2 := (summable_nat_add_iff 1).mpr h
  simpa using h2

theorem lb_tsum_rpow_le (η : ℝ) (hη : 0 < η) :
    ∑' m : ℕ, ((m : ℝ) + 1) ^ (-η - 1) ≤ 1 + 1 / η := by
  apply Real.tsum_le_of_sum_range_le (fun m => by positivity)
  intro N
  have e := lb_sum_range_shift (fun n : ℕ => (n : ℝ) ^ (-(1 + η))) N
  simp only [Nat.cast_add, Nat.cast_one] at e
  have e2 : (-η - 1) = -(1 + η) := by ring
  rw [e2, e]
  exact pd_sum_rpow_le η hη N

theorem lb_rpow_mono (m : ℕ) {a b : ℝ} (hab : a ≤ b) :
    ((m : ℝ) + 1) ^ a ≤ ((m : ℝ) + 1) ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]) hab

/-! ### The continuation `Lps` -/

/-- The `m`-th term of the Abel form, index shifted: `S_χ(m+1)((m+1)^{-s} − (m+2)^{-s})`. -/
noncomputable def LpsTerm {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) (s : ℂ) : ℂ :=
  charSum χ (m + 1) * (((m : ℂ) + 1) ^ (-s) - ((m : ℂ) + 2) ^ (-s))

/-- **The partial-summation continuation** `Lps(χ, s) = Σ_{n ⩾ 1} S_χ(n)(n^{-s} − (n+1)^{-s})`
(discrete Abel form, chosen over the integral form because it needs only termwise bounds and the
locally uniform limit theorem, no differentiation under an integral sign). -/
noncomputable def Lps {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∑' m : ℕ, LpsTerm χ m s

theorem LpsTerm_norm_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (m : ℕ) (s : ℂ) (hs : -1 ≤ s.re) :
    ‖LpsTerm χ m s‖ ≤ q * ‖s‖ * ((m : ℝ) + 1) ^ (-s.re - 1) := by
  unfold LpsTerm
  rw [norm_mul, mul_assoc]
  exact mul_le_mul (charSum_norm_le hχ _) (lb_cpow_step_le s hs m) (norm_nonneg _)
    (Nat.cast_nonneg q)

theorem LpsTerm_norm_le_of {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (m : ℕ) (s : ℂ) {η R : ℝ} (hη : η ≤ s.re) (hR : ‖s‖ ≤ R) (hη0 : 0 < η) :
    ‖LpsTerm χ m s‖ ≤ q * R * ((m : ℝ) + 1) ^ (-η - 1) := by
  refine (LpsTerm_norm_le hχ m s (by linarith)).trans ?_
  have h1 : ((m : ℝ) + 1) ^ (-s.re - 1) ≤ ((m : ℝ) + 1) ^ (-η - 1) :=
    lb_rpow_mono m (by linarith)
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  calc (q : ℝ) * ‖s‖ * ((m : ℝ) + 1) ^ (-s.re - 1)
      ≤ q * R * ((m : ℝ) + 1) ^ (-η - 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hR hq) h1 (by positivity)
          (mul_nonneg hq ((norm_nonneg s).trans hR))

theorem LpsTerm_differentiable {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) :
    Differentiable ℂ (LpsTerm χ m) := by
  intro w
  unfold LpsTerm
  have h1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have h2 : ((m : ℂ) + 2) ≠ 0 := by
    have : ((m : ℂ) + 2) = ((m + 2 : ℕ) : ℂ) := by push_cast; ring
    rw [this]; exact_mod_cast (by omega : m + 2 ≠ 0)
  apply DifferentiableAt.const_mul
  exact (differentiableAt_id.neg.const_cpow (Or.inl h1)).sub
    (differentiableAt_id.neg.const_cpow (Or.inl h2))

theorem Lps_summable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) : Summable (fun m => LpsTerm χ m s) := by
  refine Summable.of_norm_bounded ((lb_summable_rpow s.re hs).mul_left ((q : ℝ) * ‖s‖)) ?_
  intro m
  have := LpsTerm_norm_le hχ m s (by linarith)
  simpa [mul_assoc] using this

/-- `Lps χ` is complex-differentiable on `Re s > 0`. -/
theorem differentiableOn_Lps {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    DifferentiableOn ℂ (Lps χ) {s : ℂ | 0 < s.re} := by
  intro s0 hs0
  have hs0' : 0 < s0.re := hs0
  set η := s0.re / 2 with hη
  have hη0 : 0 < η := by positivity
  set U : Set ℂ := {w : ℂ | η < w.re} ∩ Metric.ball s0 1 with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const continuous_re).inter Metric.isOpen_ball
  have hmem : s0 ∈ U := ⟨show η < s0.re by linarith, Metric.mem_ball_self one_pos⟩
  have hdiff : DifferentiableOn ℂ (fun w => ∑' m : ℕ, LpsTerm χ m w) U := by
    refine differentiableOn_tsum_of_summable_norm
      ((lb_summable_rpow η hη0).mul_left ((q : ℝ) * (‖s0‖ + 1)))
      (fun m => (LpsTerm_differentiable χ m).differentiableOn) hUo ?_
    intro m w hw
    have hwre : η ≤ w.re := le_of_lt hw.1
    have hwR : ‖w‖ ≤ ‖s0‖ + 1 := by
      have := hw.2
      rw [Metric.mem_ball, dist_eq_norm] at this
      have := norm_le_insert' w s0
      linarith [norm_sub_norm_le w s0]
    have := LpsTerm_norm_le_of hχ m w hwre hwR hη0
    simpa [mul_assoc] using this
  exact (hdiff.differentiableAt (hUo.mem_nhds hmem)).differentiableWithinAt

/-! ### The identification with `LFunction` -/

theorem lb_cast_succ_add_one (N : ℕ) : ((N + 1 : ℕ) : ℂ) + 1 = (N : ℂ) + 2 := by
  push_cast; ring

/-- Abel summation for the partial sums of the Dirichlet series. -/
theorem lb_abel_partial {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (N : ℕ) :
    ∑ m ∈ Finset.range N, χ ((m + 1 : ℕ) : ZMod q) * ((m : ℂ) + 1) ^ (-s)
      = charSum χ N * ((N : ℂ) + 1) ^ (-s) + ∑ m ∈ Finset.range N, LpsTerm χ m s := by
  induction N with
  | zero => simp [charSum_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, lb_cast_succ_add_one, charSum_succ]
    unfold LpsTerm
    rw [charSum_succ]
    push_cast
    ring

theorem lb_tendsto_rpow_succ {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun N : ℕ => ((N : ℝ) + 1) ^ (-σ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  exact (tendsto_rpow_neg_atTop hσ).comp h1

theorem lb_boundary_tendsto {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun N : ℕ => charSum χ N * ((N : ℂ) + 1) ^ (-s)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun N : ℕ => (q : ℝ) * ((N : ℝ) + 1) ^ (-s.re)) atTop (𝓝 0) := by
    simpa using (lb_tendsto_rpow_succ hs).const_mul (q : ℝ)
  refine squeeze_zero_norm (fun N => ?_) hlim
  rw [norm_mul]
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have e : ((N : ℂ) + 1) = (((N : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [e, norm_cpow_eq_rpow_re_of_pos hpos, neg_re]
  exact mul_le_mul_of_nonneg_right (charSum_norm_le hχ N) (by positivity)

theorem lb_LSeries_partial_tendsto {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 1 < s.re) :
    Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N, χ ((m + 1 : ℕ) : ZMod q) * ((m : ℂ) + 1) ^ (-s))
      atTop (𝓝 (LSeries (fun n => χ n) s)) := by
  have hsum : HasSum (LSeries.term (fun n => χ n) s) (LSeries (fun n => χ n) s) :=
    (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs).LSeriesHasSum
  have hshift := (hasSum_nat_add_iff' 1).mpr hsum
  simp only [Finset.range_one, Finset.sum_singleton, LSeries.term_zero, sub_zero] at hshift
  have ht := hshift.tendsto_sum_nat
  refine ht.congr (fun N => Finset.sum_congr rfl (fun m _ => ?_))
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero m), cpow_neg, div_eq_mul_inv]
  push_cast
  ring

/-- On `Re s > 1` the Dirichlet series equals the Abel form. -/
theorem LSeries_eq_Lps {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {s : ℂ} (hs : 1 < s.re) : LSeries (fun n => χ n) s = Lps χ s := by
  have h1 := lb_LSeries_partial_tendsto χ hs
  have h2 : Tendsto (fun N : ℕ => charSum χ N * ((N : ℂ) + 1) ^ (-s)
      + ∑ m ∈ Finset.range N, LpsTerm χ m s) atTop (𝓝 (0 + Lps χ s)) :=
    (lb_boundary_tendsto hχ (by linarith)).add
      (Lps_summable hχ (by linarith)).hasSum.tendsto_sum_nat
  rw [zero_add] at h2
  refine tendsto_nhds_unique h1 (h2.congr (fun N => ?_))
  rw [lb_abel_partial]

/-- **The identification.** For a non-principal character `χ` mod `q ⩾ 1` and `Re s > 0`,
mathlib's `LFunction χ s` equals the partial-summation continuation `Lps χ s`. -/
theorem LFunction_eq_Lps {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) : DirichletCharacter.LFunction χ s = Lps χ s := by
  set U : Set ℂ := {s : ℂ | 0 < s.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hf : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) U :=
    ((DirichletCharacter.differentiable_LFunction hχ).differentiableOn).analyticOnNhd hUo
  have hg : AnalyticOnNhd ℂ (Lps χ) U := (differentiableOn_Lps hχ).analyticOnNhd hUo
  have hpc : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have h2 : (2 : ℂ) ∈ U := by simp [hU]
  have hev : DirichletCharacter.LFunction χ =ᶠ[𝓝 (2 : ℂ)] Lps χ := by
    have ho : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [ho.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with w hw
    rw [DirichletCharacter.LFunction_eq_LSeries χ hw, LSeries_eq_Lps hχ hw]
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hpc h2 hev hs

/-! ### B1: the non-principal bound, uniform in the modulus -/

theorem Lps_norm_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {s : ℂ} {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hs : σ₀ ≤ s.re) :
    ‖Lps χ s‖ ≤ q * ‖s‖ * (1 + 1 / σ₀) := by
  have hu := (lb_summable_rpow σ₀ hσ₀).mul_left ((q : ℝ) * ‖s‖)
  have hb : ‖Lps χ s‖ ≤ ∑' m : ℕ, (q : ℝ) * ‖s‖ * ((m : ℝ) + 1) ^ (-σ₀ - 1) :=
    tsum_of_norm_bounded hu.hasSum (fun m => LpsTerm_norm_le_of hχ m s hs le_rfl hσ₀)
  rw [tsum_mul_left] at hb
  have hq : (0 : ℝ) ≤ q * ‖s‖ := mul_nonneg (Nat.cast_nonneg q) (norm_nonneg s)
  exact hb.trans (mul_le_mul_of_nonneg_left (lb_tsum_rpow_le σ₀ hσ₀) hq)

/-- **B1.** For `σ₀ > 0` there is `K` (depending only on `σ₀`) with
`‖L(s, χ)‖ ⩽ K q (‖s‖ + 2)` for every modulus `q ⩾ 1`, every non-principal `χ` mod `q` and every
`s` with `Re s ⩾ σ₀`. Here `K = 1 + 1/σ₀`. -/
theorem LFunction_norm_le_nonprincipal (σ₀ : ℝ) (hσ₀ : 0 < σ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, σ₀ ≤ s.re →
        ‖DirichletCharacter.LFunction χ s‖ ≤ K * q * (‖s‖ + 2) := by
  refine ⟨1 + 1 / σ₀, by positivity, fun q _ χ hχ s hs => ?_⟩
  rw [LFunction_eq_Lps hχ (by linarith)]
  refine (Lps_norm_le hχ hσ₀ hs).trans ?_
  have hK : 0 ≤ 1 + 1 / σ₀ := by positivity
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have : (q : ℝ) * ‖s‖ ≤ q * (‖s‖ + 2) := mul_le_mul_of_nonneg_left (by linarith) hq
  nlinarith [mul_le_mul_of_nonneg_right this hK]

/-! ### The Riemann zeta function: `(s − 1)ζ(s)` on `Re s > 0` -/

/-- The `m`-th term of the regularised zeta series:
`(s−1)(m+1)^{-s} − ((m+1)^{1−s} − (m+2)^{1−s})`. -/
noncomputable def zetaRegTerm (m : ℕ) (s : ℂ) : ℂ :=
  (s - 1) * ((m : ℂ) + 1) ^ (-s) - (((m : ℂ) + 1) ^ (1 - s) - ((m : ℂ) + 2) ^ (1 - s))

/-- `Σ_m zetaRegTerm m s`; on `Re s > 0` it equals `(s − 1)ζ(s) − 1` (`sub_one_mul_riemannZeta_eq`). -/
noncomputable def zetaReg (s : ℂ) : ℂ := ∑' m : ℕ, zetaRegTerm m s

/-- Second-order mean value bound: `‖zetaRegTerm m s‖ ⩽ ‖s − 1‖‖s‖(m+1)^{-σ-1}` for `σ ⩾ −1`. -/
theorem zetaRegTerm_norm_le (m : ℕ) (s : ℂ) (hs : -1 ≤ s.re) :
    ‖zetaRegTerm m s‖ ≤ ‖s - 1‖ * ‖s‖ * ((m : ℝ) + 1) ^ (-s.re - 1) := by
  set n : ℝ := (m : ℝ) + 1 with hn
  have hn0 : 0 < n := by positivity
  set c : ℂ := (1 - s) * (n : ℂ) ^ (-s) with hc
  set g : ℝ → ℂ := fun t => (t : ℂ) ^ (1 - s) - (n : ℂ) ^ (1 - s) - c * ((t : ℂ) - n) with hg
  set C : ℝ := ‖s - 1‖ * ‖s‖ * n ^ (-s.re - 1) with hC
  have hderiv : ∀ x ∈ Set.Icc n (n + 1), HasDerivWithinAt g
      ((1 - s) * (x : ℂ) ^ (-s) - c) (Set.Icc n (n + 1)) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hn0 hx.1
    have h1 := lb_hasDerivAt_cpow (1 - s) hx0
    rw [show (1 - s) - 1 = -s by ring] at h1
    have h2 : HasDerivAt (fun t : ℝ => c * ((t : ℂ) - n)) (c * 1) x :=
      ((hasDerivAt_id x).ofReal_comp.sub_const (n : ℂ)).const_mul c
    rw [mul_one] at h2
    exact ((h1.sub_const ((n : ℂ) ^ (1 - s))).sub h2).hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Ico n (n + 1), ‖(1 - s) * (x : ℂ) ^ (-s) - c‖ ≤ C := by
    intro x hx
    have e : (1 - s) * (x : ℂ) ^ (-s) - c = (1 - s) * ((x : ℂ) ^ (-s) - (n : ℂ) ^ (-s)) := by
      rw [hc]; ring
    rw [e, norm_mul, show ‖1 - s‖ = ‖s - 1‖ from norm_sub_rev _ _]
    have h := lb_cpow_neg_sub_le s hs hn0 hx.1
    have hxn : x - n ≤ 1 := by linarith [hx.2]
    have hpos : 0 ≤ ‖s‖ * n ^ (-s.re - 1) := by positivity
    have : ‖(x : ℂ) ^ (-s) - (n : ℂ) ^ (-s)‖ ≤ ‖s‖ * n ^ (-s.re - 1) := by
      refine h.trans ?_
      nlinarith [hx.1]
    rw [hC, mul_assoc]
    exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound (n + 1)
    ⟨by linarith, le_rfl⟩
  have hgn : g n = 0 := by simp [hg]
  have hgn1 : g (n + 1) = zetaRegTerm m s := by
    simp only [hg, hc, zetaRegTerm, hn]
    push_cast
    ring_nf
  rw [hgn, sub_zero, hgn1, show n + 1 - n = 1 by ring, mul_one] at hmvt
  exact hmvt

theorem zetaRegTerm_differentiable (m : ℕ) : Differentiable ℂ (zetaRegTerm m) := by
  intro w
  unfold zetaRegTerm
  have h1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have h2 : ((m : ℂ) + 2) ≠ 0 := by
    have : ((m : ℂ) + 2) = ((m + 2 : ℕ) : ℂ) := by push_cast; ring
    rw [this]; exact_mod_cast (by omega : m + 2 ≠ 0)
  exact ((differentiableAt_id.sub_const 1).mul
    (differentiableAt_id.neg.const_cpow (Or.inl h1))).sub
    (((differentiableAt_const 1).sub differentiableAt_id).const_cpow (Or.inl h1) |>.sub
      (((differentiableAt_const 1).sub differentiableAt_id).const_cpow (Or.inl h2)))

theorem zetaRegTerm_norm_le_of (m : ℕ) (s : ℂ) {η R : ℝ} (hη : η ≤ s.re) (hR : ‖s‖ ≤ R)
    (hη0 : 0 < η) : ‖zetaRegTerm m s‖ ≤ (R + 1) * R * ((m : ℝ) + 1) ^ (-η - 1) := by
  refine (zetaRegTerm_norm_le m s (by linarith)).trans ?_
  have h1 : ((m : ℝ) + 1) ^ (-s.re - 1) ≤ ((m : ℝ) + 1) ^ (-η - 1) :=
    lb_rpow_mono m (by linarith)
  have hs1 : ‖s - 1‖ ≤ R + 1 := by
    have := norm_sub_le s 1; simp at this; linarith
  have hR0 : 0 ≤ R := (norm_nonneg s).trans hR
  exact mul_le_mul (mul_le_mul hs1 hR (norm_nonneg _) (by linarith)) h1 (by positivity)
    (by positivity)

theorem zetaReg_summable {s : ℂ} (hs : 0 < s.re) : Summable (fun m => zetaRegTerm m s) := by
  refine Summable.of_norm_bounded ((lb_summable_rpow s.re hs).mul_left (‖s - 1‖ * ‖s‖)) ?_
  intro m
  simpa [mul_assoc] using zetaRegTerm_norm_le m s (by linarith)

theorem differentiableOn_zetaReg : DifferentiableOn ℂ zetaReg {s : ℂ | 0 < s.re} := by
  intro s0 hs0
  have hs0' : 0 < s0.re := hs0
  set η := s0.re / 2 with hη
  have hη0 : 0 < η := by positivity
  set U : Set ℂ := {w : ℂ | η < w.re} ∩ Metric.ball s0 1 with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const continuous_re).inter Metric.isOpen_ball
  have hmem : s0 ∈ U := ⟨show η < s0.re by linarith, Metric.mem_ball_self one_pos⟩
  have hdiff : DifferentiableOn ℂ (fun w => ∑' m : ℕ, zetaRegTerm m w) U := by
    refine differentiableOn_tsum_of_summable_norm
      ((lb_summable_rpow η hη0).mul_left ((‖s0‖ + 1 + 1) * (‖s0‖ + 1)))
      (fun m => (zetaRegTerm_differentiable m).differentiableOn) hUo ?_
    intro m w hw
    have hwre : η ≤ w.re := le_of_lt hw.1
    have hwR : ‖w‖ ≤ ‖s0‖ + 1 := by
      have := hw.2
      rw [Metric.mem_ball, dist_eq_norm] at this
      linarith [norm_sub_norm_le w s0]
    simpa [mul_assoc] using zetaRegTerm_norm_le_of m w hwre hwR hη0
  exact (hdiff.differentiableAt (hUo.mem_nhds hmem)).differentiableWithinAt

theorem lb_zeta_partial (s : ℂ) (N : ℕ) :
    ∑ m ∈ Finset.range N, zetaRegTerm m s
      = (s - 1) * ∑ m ∈ Finset.range N, ((m : ℂ) + 1) ^ (-s) - (1 - ((N : ℂ) + 1) ^ (1 - s)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, lb_cast_succ_add_one]
    unfold zetaRegTerm
    ring

theorem lb_cpow_succ_norm (N : ℕ) (w : ℂ) :
    ‖((N : ℂ) + 1) ^ w‖ = ((N : ℝ) + 1) ^ w.re := by
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have e : ((N : ℂ) + 1) = (((N : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [e, norm_cpow_eq_rpow_re_of_pos hpos]

theorem lb_zeta_tendsto {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N, ((m : ℂ) + 1) ^ (-s)) atTop
      (𝓝 (riemannZeta s)) := by
  have hsum : Summable (fun m : ℕ => ((m : ℂ) + 1) ^ (-s)) := by
    refine Summable.of_norm_bounded (lb_summable_rpow (s.re - 1) (by linarith)) (fun m => ?_)
    rw [lb_cpow_succ_norm, neg_re]
    exact le_of_eq (by ring_nf)
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  have e : (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) = (fun m : ℕ => ((m : ℂ) + 1) ^ (-s)) := by
    funext n; rw [cpow_neg, one_div]
  rw [e]
  exact hsum.hasSum.tendsto_sum_nat

theorem lb_cpow_one_sub_tendsto {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N : ℕ => ((N : ℂ) + 1) ^ (1 - s)) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun N => le_of_eq (lb_cpow_succ_norm N (1 - s))) ?_
  have h := lb_tendsto_rpow_succ (σ := s.re - 1) (by linarith)
  refine h.congr (fun N => ?_)
  congr 1; simp

/-- On `Re s > 1`: `zetaReg s = (s − 1)ζ(s) − 1`. -/
theorem zetaReg_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    zetaReg s = (s - 1) * riemannZeta s - 1 := by
  have h1 : Tendsto (fun N : ℕ => (s - 1) * ∑ m ∈ Finset.range N, ((m : ℂ) + 1) ^ (-s)
      - (1 - ((N : ℂ) + 1) ^ (1 - s))) atTop (𝓝 ((s - 1) * riemannZeta s - (1 - 0))) :=
    ((lb_zeta_tendsto hs).const_mul (s - 1)).sub (tendsto_const_nhds.sub
      (lb_cpow_one_sub_tendsto hs))
  rw [sub_zero] at h1
  have h2 := (zetaReg_summable (by linarith : 0 < s.re)).hasSum.tendsto_sum_nat
  refine tendsto_nhds_unique h2 (h1.congr (fun N => ?_))
  rw [lb_zeta_partial]

/-- For `s ≠ 1`, `LFunctionTrivChar₁ 1 s = (s − 1)ζ(s)`. -/
theorem lb_trivChar₁_one_eq {s : ℂ} (hs : s ≠ 1) :
    DirichletCharacter.LFunctionTrivChar₁ 1 s = (s - 1) * riemannZeta s := by
  rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs,
    DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs]
  simp

/-- `1 + zetaReg` is the entire function `LFunctionTrivChar₁ 1` on `Re s > 0`. -/
theorem one_add_zetaReg_eq {s : ℂ} (hs : 0 < s.re) :
    1 + zetaReg s = DirichletCharacter.LFunctionTrivChar₁ 1 s := by
  set U : Set ℂ := {s : ℂ | 0 < s.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hf : AnalyticOnNhd ℂ (fun s => 1 + zetaReg s) U :=
    (differentiableOn_zetaReg.const_add 1).analyticOnNhd hUo
  have hg : AnalyticOnNhd ℂ (DirichletCharacter.LFunctionTrivChar₁ 1) U :=
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).differentiableOn.analyticOnNhd hUo
  have hpc : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have h2 : (2 : ℂ) ∈ U := by simp [hU]
  have hev : (fun s => 1 + zetaReg s) =ᶠ[𝓝 (2 : ℂ)] DirichletCharacter.LFunctionTrivChar₁ 1 := by
    have ho : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [ho.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with w hw
    have hw1 : w ≠ 1 := by intro h; rw [h] at hw; simp at hw
    rw [zetaReg_eq_of_one_lt_re hw, lb_trivChar₁_one_eq hw1]
    ring
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hpc h2 hev hs

/-- `(s − 1)ζ(s) = 1 + zetaReg s` for `s ≠ 1` with `Re s > 0`. -/
theorem sub_one_mul_riemannZeta_eq {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    (s - 1) * riemannZeta s = 1 + zetaReg s := by
  rw [one_add_zetaReg_eq hs, lb_trivChar₁_one_eq hs1]

theorem zetaReg_norm_le {s : ℂ} {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hs : σ₀ ≤ s.re) :
    ‖zetaReg s‖ ≤ ‖s - 1‖ * ‖s‖ * (1 + 1 / σ₀) := by
  have hu := (lb_summable_rpow σ₀ hσ₀).mul_left (‖s - 1‖ * ‖s‖)
  have hb : ‖zetaReg s‖ ≤ ∑' m : ℕ, ‖s - 1‖ * ‖s‖ * ((m : ℝ) + 1) ^ (-σ₀ - 1) := by
    refine tsum_of_norm_bounded hu.hasSum (fun m => ?_)
    refine (zetaRegTerm_norm_le m s (by linarith)).trans ?_
    exact mul_le_mul_of_nonneg_left (lb_rpow_mono m (by linarith)) (by positivity)
  rw [tsum_mul_left] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (lb_tsum_rpow_le σ₀ hσ₀) (by positivity))

/-- **The Riemann zeta function.** For `σ₀ > 0` there is `K` (here `2 + 1/σ₀`) with
`‖(s − 1)ζ(s)‖ ⩽ K (‖s‖ + 2)²` for every `s ≠ 1` with `Re s ⩾ σ₀`. -/
theorem sub_one_mul_riemannZeta_norm_le (σ₀ : ℝ) (hσ₀ : 0 < σ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℂ, s ≠ 1 → σ₀ ≤ s.re →
      ‖(s - 1) * riemannZeta s‖ ≤ K * (‖s‖ + 2) ^ 2 := by
  refine ⟨2 + 1 / σ₀, by positivity, fun s hs1 hs => ?_⟩
  rw [sub_one_mul_riemannZeta_eq (by linarith) hs1]
  have hz := zetaReg_norm_le hσ₀ hs
  have hs1' : ‖s - 1‖ ≤ ‖s‖ + 1 := by
    have := norm_sub_le s 1; simp at this; linarith
  have ha : 0 ≤ ‖s‖ := norm_nonneg s
  have hk : 0 ≤ 1 / σ₀ := by positivity
  have hprod : ‖s - 1‖ * ‖s‖ ≤ (‖s‖ + 2) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hs1' ha]
  have hprod0 : 0 ≤ ‖s - 1‖ * ‖s‖ := by positivity
  calc ‖1 + zetaReg s‖ ≤ 1 + ‖zetaReg s‖ := by
        have := norm_add_le 1 (zetaReg s); simpa using this
    _ ≤ 1 + ‖s - 1‖ * ‖s‖ * (1 + 1 / σ₀) := by linarith
    _ ≤ (2 + 1 / σ₀) * (‖s‖ + 2) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (‖s‖ + 2) ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right hprod hk]

/-! ### The principal character mod `q` -/

theorem lb_euler_factor_norm_le (q : ℕ) [NeZero q] {s : ℂ} (hs : 0 ≤ s.re) :
    ‖∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))‖ ≤ q := by
  rw [norm_prod]
  have hle : ∀ p ∈ q.primeFactors, ‖1 - (p : ℂ) ^ (-s)‖ ≤ (p : ℝ) := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    have hnorm : ‖(p : ℂ) ^ (-s)‖ ≤ 1 := by
      have e : (p : ℂ) = ((p : ℝ) : ℂ) := by push_cast; rfl
      rw [e, norm_cpow_eq_rpow_re_of_pos hp0, neg_re]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ p))
        (by linarith)
    have := norm_sub_le (1 : ℂ) ((p : ℂ) ^ (-s))
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    simp at this
    linarith
  calc ∏ p ∈ q.primeFactors, ‖1 - (p : ℂ) ^ (-s)‖ ≤ ∏ p ∈ q.primeFactors, (p : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hle
    _ = ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ q := by
        exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q))
          (Nat.prod_primeFactors_dvd q)

/-- **The principal character.** For `σ₀ > 0` there is `K` (here `2 + 1/σ₀`) with
`‖(s − 1) L(s, χ₀)‖ ⩽ K q (‖s‖ + 2)²` for every modulus `q ⩾ 1` and every `s ≠ 1` with
`Re s ⩾ σ₀`, `χ₀` the principal character mod `q`. -/
theorem sub_one_mul_LFunction_one_norm_le (σ₀ : ℝ) (hσ₀ : 0 < σ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (q : ℕ) [NeZero q] (s : ℂ), s ≠ 1 → σ₀ ≤ s.re →
      ‖(s - 1) * DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s‖
        ≤ K * q * (‖s‖ + 2) ^ 2 := by
  obtain ⟨K, hK, hb⟩ := sub_one_mul_riemannZeta_norm_le σ₀ hσ₀
  refine ⟨K, hK, fun q _ s hs1 hs => ?_⟩
  have e : (s - 1) * DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s
      = (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))) * ((s - 1) * riemannZeta s) := by
    have := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := q) hs1
    rw [DirichletCharacter.LFunctionTrivChar] at this
    rw [this]; ring
  rw [e, norm_mul]
  have h1 := lb_euler_factor_norm_le q (s := s) (by linarith)
  have h2 := hb s hs1 hs
  calc ‖∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))‖ * ‖(s - 1) * riemannZeta s‖
      ≤ q * (K * (‖s‖ + 2) ^ 2) :=
        mul_le_mul h1 h2 (norm_nonneg _) (Nat.cast_nonneg q)
    _ = K * q * (‖s‖ + 2) ^ 2 := by ring

end PsiQ2
