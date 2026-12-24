import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Meromorphic.FactorizedRational
import Mathlib.Analysis.Calculus.LogDeriv

/-!
# Landau's lemma (Brief 86, WS1)

Pure complex analysis, with no arithmetic input.

* `borelCaratheodory_deriv`: the derivative form of the Borel–Carathéodory theorem. If `f` is
  holomorphic on `ball c R`, `Re f ≤ M` there and `f c = 0`, then `‖f′ z‖ ≤ 24 M / R` for
  `‖z − c‖ ≤ R / 2`. Route: mathlib's `Complex.borelCaratheodory_zero` at radius `3R/4`, then
  Cauchy's estimate (`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`) on circles of
  radius `R/4`.
* `landau_divide`: dividing out the zeros in `closedBall c (2R)`, through mathlib's
  `MeromorphicOn.extract_zeros_poles` and factorized rational functions.
* `landau_lemma` (Koukoulopoulos, Lemma 8.6(a)): if `g` is analytic near `closedBall c (4R)`,
  `g c ≠ 0` and `‖g‖ ≤ e^M ‖g c‖` on `sphere c (4R)`, then for `‖z − c‖ ≤ R` with `g z ≠ 0`,
  `‖g′/g (z) − Σᶠ ρ, m(ρ)/(z − ρ)‖ ≤ 12 M / R`, the sum over the zeros in `closedBall c (2R)`
  with multiplicity `m` = `MeromorphicOn.divisor`.
* `landau_zero_count` (Lemma 8.6(b)): under the same bound, the number of zeros in
  `closedBall c (2R)`, with multiplicity, is at most `M / log 2`, from mathlib's
  `AnalyticOnNhd.sum_divisor_le` (Jensen).

Source: Koukoulopoulos, GSM 203, Lemma 8.5 (p. 89) and Lemma 8.6 (p. 90). The book's constants
are 32 for the derivative (Lemma 8.5 at `k = 1`, `δ = 1/2`) and 16 in Lemma 8.6(a); its
Lemma 8.6(b) counts the zeros in `|z| ⩽ R` from a bound on `|z| = 2R` and gets `2M`. The
constants here are those this proof gives (24, 12, and `M / log 2` with the radii `2R` and
`4R`).
-/

open Complex Metric Set Filter Topology MeromorphicOn

namespace PsiQ2

/-! ### 1. Borel–Carathéodory, derivative form -/

/-- Borel–Carathéodory at radius `3R/4`, translated to centre `c`. -/
theorem landau_bc_value {f : ℂ → ℂ} {c : ℂ} {R M : ℝ} (hR : 0 < R) (hM : 0 < M)
    (hf : DifferentiableOn ℂ f (ball c R)) (hre : ∀ z ∈ ball c R, (f z).re ≤ M) (hc : f c = 0)
    {w : ℂ} (hw : ‖w - c‖ ≤ 3 * R / 4) : ‖f w‖ ≤ 6 * M := by
  set F : ℂ → ℂ := fun z => f (z + c) with hFdef
  have hmem : ∀ z ∈ ball (0 : ℂ) R, z + c ∈ ball c R := by
    intro z hz
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right]
    exact mem_ball_zero_iff.mp hz
  have hF : DifferentiableOn ℂ F (ball 0 R) := by
    intro z hz
    exact (((hf _ (hmem z hz)).differentiableAt (isOpen_ball.mem_nhds (hmem z hz))).comp z
      (differentiableAt_id.add_const c)).differentiableWithinAt
  have hF₁ : MapsTo F (ball 0 R) {z | z.re ≤ M} := fun z hz => hre _ (hmem z hz)
  have hwR : w - c ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff]; linarith
  have h := Complex.borelCaratheodory_zero hM hF hF₁ hR hwR (by simp [F, hc])
  have hFw : F (w - c) = f w := by simp [F]
  rw [hFw] at h
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg hM.le (sub_nonneg.mpr hw)]

/-- **Borel–Carathéodory, derivative form.** If `f` is holomorphic on `ball c R`, `Re f ≤ M`
there and `f c = 0`, then `‖f′ z‖ ≤ 24 M / R` for `‖z − c‖ ≤ R / 2`. -/
theorem borelCaratheodory_deriv {f : ℂ → ℂ} {c : ℂ} {R M : ℝ} (hR : 0 < R) (hM : 0 < M)
    (hf : DifferentiableOn ℂ f (ball c R)) (hre : ∀ z ∈ ball c R, (f z).re ≤ M) (hc : f c = 0)
    {z : ℂ} (hz : ‖z - c‖ ≤ R / 2) : ‖deriv f z‖ ≤ 24 * M / R := by
  have hsub : closedBall z (R / 4) ⊆ ball c R := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_ball, dist_eq_norm]
    calc ‖w - c‖ = ‖(w - z) + (z - c)‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z - c‖ := norm_add_le _ _
      _ < R := by linarith
  have hd : DiffContOnCl ℂ f (ball z (R / 4)) := hf.diffContOnCl_ball hsub
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) hd
    (C := 6 * M) (fun w hw => by
      apply landau_bc_value hR hM hf hre hc
      rw [mem_sphere, dist_eq_norm] at hw
      calc ‖w - c‖ = ‖(w - z) + (z - c)‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z - c‖ := norm_add_le _ _
        _ ≤ 3 * R / 4 := by linarith)
  refine h.trans (le_of_eq ?_)
  field_simp
  ring

/-! ### 2. Dividing out the zeros -/

/-- A factorized rational function with finite support, evaluated as a finite product. -/
theorem factorizedRational_apply_eq_prod {d : ℂ → ℤ} (hd : d.support.Finite) (x : ℂ) :
    (∏ᶠ u, (· - u) ^ d u) x = ∏ u ∈ hd.toFinset, (x - u) ^ d u := by
  rw [Function.FactorizedRational.finprod_eq_fun hd]
  dsimp only
  rw [finprod_eq_prod_of_mulSupport_subset (s := hd.toFinset)]
  intro u hu
  simp only [Set.Finite.coe_toFinset, Function.mem_support]
  intro h0
  apply hu
  simp [h0]

/-- Splitting a factorized rational function with non-negative exponents. -/
theorem factorizedRational_add_apply {d₁ d₂ : ℂ → ℤ} (h₁ : d₁.support.Finite)
    (h₂ : d₂.support.Finite) (n₁ : ∀ u, 0 ≤ d₁ u) (n₂ : ∀ u, 0 ≤ d₂ u) (x : ℂ) :
    (∏ᶠ u, (· - u) ^ (d₁ u + d₂ u)) x =
      (∏ᶠ u, (· - u) ^ d₁ u) x * (∏ᶠ u, (· - u) ^ d₂ u) x := by
  have h₁₂ : (fun u => d₁ u + d₂ u).support.Finite :=
    (h₁.union h₂).subset (Function.support_add _ _)
  rw [Function.FactorizedRational.finprod_eq_fun h₁₂,
    Function.FactorizedRational.finprod_eq_fun h₁, Function.FactorizedRational.finprod_eq_fun h₂]
  dsimp only
  rw [← finprod_mul_distrib]
  · refine finprod_congr fun u => ?_
    rw [zpow_add']
    by_cases h : x - u = 0
    · right
      by_cases hs : d₁ u + d₂ u = 0
      · right; constructor <;> linarith [n₁ u, n₂ u]
      · left; exact hs
    · left; exact h
  · refine h₁.subset fun u hu => ?_
    simp only [Function.mem_mulSupport] at hu
    intro h0; apply hu; simp [h0]
  · refine h₂.subset fun u hu => ?_
    simp only [Function.mem_mulSupport] at hu
    intro h0; apply hu; simp [h0]

/-- An analytic function on a closed disc that is non-zero at the centre has finite order at
every point of the disc. -/
theorem landau_order_ne_top {g : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hg : AnalyticOnNhd ℂ g (closedBall c r)) (hgc : g c ≠ 0) :
    ∀ u : closedBall c r, meromorphicOrderAt g u ≠ ⊤ := by
  intro u
  refine meromorphicOrderAt_ne_top_of_isPreconnected hg.meromorphicOn
    (convex_closedBall c r).isPreconnected (mem_closedBall_self hr) u.2 ?_
  rw [(hg c (mem_closedBall_self hr)).meromorphicOrderAt_eq,
    (hg c (mem_closedBall_self hr)).analyticOrderAt_eq_zero.mpr hgc]
  simp

/-- **Dividing out the zeros.** If `g` is analytic near `closedBall c (4R)` and `g c ≠ 0`, then
`g = P · G` on `closedBall c (4R)`, where `P` is the factorized rational function of the zeros of
`g` in `closedBall c (2R)` (with multiplicity) and `G` is analytic near `closedBall c (4R)` and
non-vanishing on `closedBall c (2R)`. -/
theorem landau_divide {g : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hg : AnalyticOnNhd ℂ g (closedBall c (4 * R))) (hgc : g c ≠ 0) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (closedBall c (4 * R)) ∧
      (∀ z ∈ closedBall c (2 * R), G z ≠ 0) ∧
      ∀ z ∈ closedBall c (4 * R),
        g z = (∏ᶠ u, (· - u) ^ (divisor g (closedBall c (2 * R)) u)) z * G z := by
  set U := closedBall c (4 * R) with hU
  set V := closedBall c (2 * R) with hV
  have hVU : V ⊆ U := closedBall_subset_closedBall (by linarith)
  have hmer : MeromorphicOn g U := hg.meromorphicOn
  have hmerV : MeromorphicOn g V := hmer.mono_set hVU
  have hfin : (divisor g U).support.Finite := (divisor g U).finiteSupport (isCompact_closedBall _ _)
  have hdfin : (divisor g V).support.Finite :=
    (divisor g V).finiteSupport (isCompact_closedBall _ _)
  obtain ⟨g₀, hg₀a, hg₀ne, heq⟩ :=
    hmer.extract_zeros_poles (landau_order_ne_top (by positivity) hg hgc) hfin
  set D : ℂ → ℤ := fun u => divisor g U u with hD
  set d : ℂ → ℤ := fun u => divisor g V u with hd
  set e : ℂ → ℤ := fun u => D u - d u with he
  have hDd : ∀ u ∈ V, D u = d u := by
    intro u hu
    simp only [hD, hd, divisor_apply hmer (hVU hu), divisor_apply hmerV hu]
  have hd0 : ∀ u, 0 ≤ d u := fun u => (hg.mono hVU).divisor_nonneg u
  have hD0 : ∀ u, 0 ≤ D u := fun u => hg.divisor_nonneg u
  have he0 : ∀ u, 0 ≤ e u := by
    intro u
    by_cases hu : u ∈ V
    · simp [he, hDd u hu]
    · have : d u = 0 := (divisor g V).apply_eq_zero_of_notMem hu
      simp only [he, this, sub_zero]; exact hD0 u
  have hefin : e.support.Finite := by
    refine (hfin.union hdfin).subset fun u hu => ?_
    simp only [Function.mem_support, he, ne_eq, sub_eq_zero] at hu
    by_contra hc
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hc
    exact hu (by simp only [hD, hd, hc.1, hc.2])
  refine ⟨(∏ᶠ u, (· - u) ^ e u) * g₀, ?_, ?_, ?_⟩
  · intro x hx
    exact (Function.FactorizedRational.analyticAt (he0 x)).mul (hg₀a x hx)
  · intro x hx
    refine mul_ne_zero (Function.FactorizedRational.ne_zero ?_) (hg₀ne ⟨x, hVU hx⟩)
    simp [he, hDd x hx]
  -- the identity `g = P_d · P_e · g₀`
  have hsplit : ∀ x, (∏ᶠ u, (· - u) ^ divisor g U u) x =
      (∏ᶠ u, (· - u) ^ d u) x * (∏ᶠ u, (· - u) ^ e u) x := by
    intro x
    rw [← factorizedRational_add_apply hdfin hefin hd0 he0 x]
    simp only [he, hD, hd, add_sub_cancel]
  set F : ℂ → ℂ := fun x =>
    (∏ᶠ u, (· - u) ^ d u) x * (((∏ᶠ u, (· - u) ^ e u) * g₀ : ℂ → ℂ) x) with hF
  have hFan : ∀ x ∈ U, AnalyticAt ℂ F x := by
    intro x hx
    exact (Function.FactorizedRational.analyticAt (hd0 x)).mul
      ((Function.FactorizedRational.analyticAt (he0 x)).mul (hg₀a x hx))
  have hball : EqOn g F (ball c (4 * R)) := by
    intro x hx
    have hxU : x ∈ U := ball_subset_closedBall hx
    have hev := (eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE.mp heq) x hxU
    have hUnhds : ∀ᶠ y in 𝓝[≠] x, y ∈ U :=
      nhdsWithin_le_nhds (mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall)
    have hNE : g =ᶠ[𝓝[≠] x] F := by
      filter_upwards [hev, hUnhds] with y hy hyU
      rw [hy hyU]
      simp only [Pi.smul_apply', smul_eq_mul, hF, Pi.mul_apply, hsplit y]
      ring
    have h := ((hg x hxU).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      (hFan x hxU).continuousAt).mp hNE
    exact h.eq_of_nhds
  intro z hz
  have hcl : EqOn g F U := by
    refine hball.of_subset_closure (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hFan x hx).continuousAt.continuousWithinAt) ball_subset_closedBall ?_
    rw [closure_ball c (by positivity)]
  rw [hcl hz]

/-- On `sphere c (4R)`, the factorized rational function of zeros in `closedBall c (2R)` is at
least as large as at the centre: each factor has `‖c − u‖ ≤ 2R ≤ ‖z − u‖`. -/
theorem landau_prod_norm_le {d : ℂ → ℤ} {c z : ℂ} {R : ℝ} (hd : d.support.Finite)
    (hd0 : ∀ u, 0 ≤ d u) (hsupp : ∀ u, d u ≠ 0 → u ∈ closedBall c (2 * R))
    (hz : z ∈ sphere c (4 * R)) :
    ‖(∏ᶠ u, (· - u) ^ d u) c‖ ≤ ‖(∏ᶠ u, (· - u) ^ d u) z‖ := by
  rw [factorizedRational_apply_eq_prod hd, factorizedRational_apply_eq_prod hd, norm_prod,
    norm_prod]
  refine Finset.prod_le_prod₀ (fun u _ => norm_nonneg _) (fun u hu => ?_)
  have hu' : d u ≠ 0 := by simpa using hu
  have huV := hsupp u hu'
  rw [mem_closedBall, dist_eq_norm] at huV
  rw [mem_sphere, dist_eq_norm] at hz
  rw [norm_zpow, norm_zpow]
  apply zpow_le_zpow_left₀ (hd0 u) (norm_nonneg _)
  have h1 : ‖c - u‖ = ‖u - c‖ := norm_sub_rev _ _
  have h2 : ‖z - c‖ ≤ ‖z - u‖ + ‖u - c‖ := by
    calc ‖z - c‖ = ‖(z - u) + (u - c)‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
  linarith

/-- The quotient `G` keeps the bound `‖G‖ ≤ e^M ‖G c‖`, first on `sphere c (4R)` and then, by the
maximum principle, on `closedBall c (4R)`. -/
theorem landau_G_bound {g G : ℂ → ℂ} {c : ℂ} {R M : ℝ} (hR : 0 < R)
    (hG : AnalyticOnNhd ℂ G (closedBall c (4 * R)))
    (hfac : ∀ z ∈ closedBall c (4 * R),
      g z = (∏ᶠ u, (· - u) ^ (divisor g (closedBall c (2 * R)) u)) z * G z)
    (hdfin : (divisor g (closedBall c (2 * R))).support.Finite)
    (hd0 : ∀ u, 0 ≤ divisor g (closedBall c (2 * R)) u)
    (hbd : ∀ z ∈ sphere c (4 * R), ‖g z‖ ≤ Real.exp M * ‖g c‖) :
    ∀ z ∈ closedBall c (4 * R), ‖G z‖ ≤ Real.exp M * ‖G c‖ := by
  set P := ∏ᶠ u, (· - u) ^ (divisor g (closedBall c (2 * R)) u) with hP
  have hc4 : c ∈ closedBall c (4 * R) := mem_closedBall_self (by positivity)
  have hsph : ∀ z ∈ sphere c (4 * R), ‖G z‖ ≤ Real.exp M * ‖G c‖ := by
    intro z hz
    have hz4 : z ∈ closedBall c (4 * R) := sphere_subset_closedBall hz
    have hzV : z ∉ closedBall c (2 * R) := by
      rw [mem_sphere] at hz
      rw [mem_closedBall, hz]
      linarith
    have hPz : P z ≠ 0 :=
      Function.FactorizedRational.ne_zero ((divisor g _).apply_eq_zero_of_notMem hzV)
    have hle := landau_prod_norm_le hdfin hd0
      (fun u hu => by
        by_contra h
        exact hu ((divisor g _).apply_eq_zero_of_notMem h)) hz
    have h1 := hbd z hz
    rw [hfac z hz4, hfac c hc4, norm_mul, norm_mul] at h1
    have hPpos : 0 < ‖P z‖ := norm_pos_iff.mpr hPz
    have h2 : ‖P z‖ * ‖G z‖ ≤ ‖P z‖ * (Real.exp M * ‖G c‖) := by
      calc ‖P z‖ * ‖G z‖ ≤ Real.exp M * (‖P c‖ * ‖G c‖) := h1
        _ ≤ Real.exp M * (‖P z‖ * ‖G c‖) := by gcongr
        _ = ‖P z‖ * (Real.exp M * ‖G c‖) := by ring
    exact le_of_mul_le_mul_left h2 hPpos
  intro z hz
  have hd : DiffContOnCl ℂ G (ball c (4 * R)) := hG.differentiableOn.diffContOnCl_ball subset_rfl
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd ?_ ?_
  · rw [frontier_ball c (by positivity)]; exact hsph
  · rw [closure_ball c (by positivity)]; exact hz

/-- The logarithmic derivative of `G` is `O(M/R)` on `closedBall c R`: a holomorphic logarithm
of `G / G c` on `ball c (2R)` has real part at most `M`, and Borel–Carathéodory (derivative form)
applies at radius `2R`. -/
theorem landau_logDeriv_G_bound {G : ℂ → ℂ} {c : ℂ} {R M : ℝ} (hR : 0 < R) (hM : 0 < M)
    (hG : AnalyticOnNhd ℂ G (closedBall c (4 * R)))
    (hne : ∀ z ∈ closedBall c (2 * R), G z ≠ 0)
    (hbd : ∀ z ∈ closedBall c (4 * R), ‖G z‖ ≤ Real.exp M * ‖G c‖)
    {z : ℂ} (hz : ‖z - c‖ ≤ R) : ‖deriv G z / G z‖ ≤ 12 * M / R := by
  have hB4 : ∀ w ∈ ball c (2 * R), w ∈ closedBall c (4 * R) := fun w hw =>
    closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hw)
  have hB2 : ∀ w ∈ ball c (2 * R), w ∈ closedBall c (2 * R) := fun w hw =>
    ball_subset_closedBall hw
  have hdiff : DifferentiableOn ℂ (fun w => deriv G w / G w) (ball c (2 * R)) := by
    intro w hw
    exact (((hG w (hB4 w hw)).deriv.differentiableAt).div
      (hG w (hB4 w hw)).differentiableAt (hne w (hB2 w hw))).differentiableWithinAt
  obtain ⟨H, hH0, hH⟩ := hdiff.isExactOn_ball.with_val_at c 0
  have hcB : c ∈ ball c (2 * R) := mem_ball_self (by positivity)
  have hKd : ∀ w ∈ ball c (2 * R),
      HasDerivAt (fun x => G x * Complex.exp (-H x)) 0 w := by
    intro w hw
    have h1 := (hG w (hB4 w hw)).differentiableAt.hasDerivAt.mul ((hH w hw).neg.cexp)
    convert h1 using 1
    have := hne w (hB2 w hw)
    field_simp
    ring
  have hconst : ∀ w ∈ ball c (2 * R), G w * Complex.exp (-H w) = G c := by
    intro w hw
    have h := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c (2 * R)).isPreconnected
      (fun x hx => (hKd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hKd x hx).deriv) hw hcB
    simpa [hH0] using h
  have hre : ∀ w ∈ ball c (2 * R), (H w).re ≤ M := by
    intro w hw
    have hGw : G w = G c * Complex.exp (H w) := by
      rw [← hconst w hw, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    have hGc : 0 < ‖G c‖ := norm_pos_iff.mpr (hne c (hB2 c hcB))
    have h1 := hbd w (hB4 w hw)
    rw [hGw, norm_mul, Complex.norm_exp, mul_comm (Real.exp M)] at h1
    exact Real.exp_le_exp.mp (le_of_mul_le_mul_left h1 hGc)
  have hHdiff : DifferentiableOn ℂ H (ball c (2 * R)) := fun w hw =>
    (hH w hw).differentiableAt.differentiableWithinAt
  have hzB : z ∈ ball c (2 * R) := by
    rw [mem_ball, dist_eq_norm]; linarith
  have h := borelCaratheodory_deriv (R := 2 * R) (by positivity) hM hHdiff hre hH0
    (z := z) (by linarith)
  rw [(hH z hzB).deriv] at h
  refine h.trans (le_of_eq ?_)
  field_simp
  ring

/-- The logarithmic derivative of `g = P · G`, at a point where `g` does not vanish. -/
theorem landau_logDeriv_split {g G : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hG : AnalyticOnNhd ℂ G (closedBall c (4 * R)))
    (hfac : ∀ z ∈ closedBall c (4 * R),
      g z = (∏ᶠ u, (· - u) ^ (divisor g (closedBall c (2 * R)) u)) z * G z)
    (hdfin : (divisor g (closedBall c (2 * R))).support.Finite)
    (hd0 : ∀ u, 0 ≤ divisor g (closedBall c (2 * R)) u)
    {z : ℂ} (hz : z ∈ ball c (4 * R)) (hgz : g z ≠ 0) :
    deriv g z / g z =
      (∑ᶠ ρ, (divisor g (closedBall c (2 * R)) ρ : ℂ) / (z - ρ)) + deriv G z / G z := by
  set d : ℂ → ℤ := fun u => divisor g (closedBall c (2 * R)) u with hd
  set S := hdfin.toFinset with hS
  have hz4 : z ∈ closedBall c (4 * R) := ball_subset_closedBall hz
  have hPfun : (∏ᶠ u, (· - u) ^ d u) = fun x => ∏ u ∈ S, (x - u) ^ d u :=
    funext (factorizedRational_apply_eq_prod hdfin)
  set P : ℂ → ℂ := fun x => ∏ u ∈ S, (x - u) ^ d u with hPdef
  have hfac' : ∀ x ∈ closedBall c (4 * R), g x = P x * G x := by
    intro x hx
    rw [hfac x hx]
    exact congrArg (· * G x) (congrFun hPfun x)
  have hev : g =ᶠ[𝓝 z] fun x => P x * G x := by
    filter_upwards [isOpen_ball.mem_nhds hz] with x hx
    exact hfac' x (ball_subset_closedBall hx)
  have hPz : P z ≠ 0 := by
    intro h; apply hgz; rw [hfac' z hz4, h, zero_mul]
  have hGz : G z ≠ 0 := by
    intro h; apply hgz; rw [hfac' z hz4, h, mul_zero]
  have hPan : AnalyticAt ℂ P z := by
    rw [← hPfun]; exact Function.FactorizedRational.analyticAt (hd0 z)
  have hfacz : ∀ u ∈ S, (z - u) ^ d u ≠ 0 := Finset.prod_ne_zero_iff.mp hPz
  have hlogP : logDeriv P z = ∑ u ∈ S, (d u : ℂ) / (z - u) := by
    have hdiffu : ∀ u ∈ S, DifferentiableAt ℂ (fun x : ℂ => (x - u) ^ d u) z := fun u _ =>
      (differentiableAt_fun_id.sub_const u).zpow (Or.inr (hd0 u))
    rw [hPdef, logDeriv_fun_prod (f := fun u x => (x - u) ^ d u) hfacz hdiffu]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hzu : z - u ≠ 0 := by
      intro h; apply hfacz u hu; rw [h, zero_zpow]
      intro h0; apply (Set.Finite.mem_toFinset hdfin).mp hu; simpa [hd] using h0
    rw [logDeriv_fun_zpow (f := fun x : ℂ => x - u) (differentiableAt_fun_id.sub_const u),
      logDeriv_apply]
    simp only [deriv_sub_const, deriv_id'']
    field_simp
  have hsum : (∑ᶠ ρ, (d ρ : ℂ) / (z - ρ)) = ∑ u ∈ S, (d u : ℂ) / (z - u) := by
    apply finsum_eq_sum_of_support_subset
    intro u hu
    rw [Function.mem_support] at hu
    rw [hS, Set.Finite.coe_toFinset, Function.mem_support]
    intro h0; apply hu; rw [show d u = 0 from h0]; simp
  calc deriv g z / g z = logDeriv (fun x => P x * G x) z := by
        rw [logDeriv_apply, ← hev.deriv_eq, ← hev.eq_of_nhds]
    _ = logDeriv P z + logDeriv G z :=
        logDeriv_mul z hPz hGz hPan.differentiableAt (hG z hz4).differentiableAt
    _ = _ := by rw [hlogP, ← hsum, logDeriv_apply]

/-- **Landau's lemma** (Koukoulopoulos, Lemma 8.6(a), in the form proved here). If `g` is
analytic near `closedBall c (4R)`, `g c ≠ 0` and `‖g‖ ≤ e^M ‖g c‖` on `sphere c (4R)`, then for
`‖z − c‖ ≤ R` with `g z ≠ 0`,
`‖g′(z)/g(z) − Σᶠ ρ, m(ρ)/(z − ρ)‖ ≤ 12 M / R`, the sum over the zeros of `g` in
`closedBall c (2R)` with multiplicity. Unconditional. -/
theorem landau_lemma {g : ℂ → ℂ} {c : ℂ} {R M : ℝ} (hR : 0 < R) (hM : 0 < M)
    (hg : AnalyticOnNhd ℂ g (closedBall c (4 * R))) (hgc : g c ≠ 0)
    (hbd : ∀ z ∈ sphere c (4 * R), ‖g z‖ ≤ Real.exp M * ‖g c‖)
    {z : ℂ} (hz : ‖z - c‖ ≤ R) (hgz : g z ≠ 0) :
    ‖deriv g z / g z - ∑ᶠ ρ, (divisor g (closedBall c (2 * R)) ρ : ℂ) / (z - ρ)‖ ≤
      12 * M / R := by
  obtain ⟨G, hGa, hGne, hfac⟩ := landau_divide hR hg hgc
  have hVU : closedBall c (2 * R) ⊆ closedBall c (4 * R) :=
    closedBall_subset_closedBall (by linarith)
  have hdfin : (divisor g (closedBall c (2 * R))).support.Finite :=
    (divisor g _).finiteSupport (isCompact_closedBall _ _)
  have hd0 : ∀ u, 0 ≤ divisor g (closedBall c (2 * R)) u :=
    fun u => (hg.mono hVU).divisor_nonneg u
  have hGbd := landau_G_bound hR hGa hfac hdfin hd0 hbd
  have hzB : z ∈ ball c (4 * R) := by
    rw [mem_ball, dist_eq_norm]; linarith
  rw [landau_logDeriv_split hGa hfac hdfin hd0 hzB hgz, add_sub_cancel_left]
  exact landau_logDeriv_G_bound hR hM hGa hGne hGbd hz

/-- **Zero count** (Koukoulopoulos, Lemma 8.6(b), in the form proved here): under the bound of
`landau_lemma` with `0 ≤ M`, the number of zeros of `g` in `closedBall c (2R)`, counted with
multiplicity, is at most `M / log 2`. From mathlib's Jensen inequality
`AnalyticOnNhd.sum_divisor_le`. Unconditional. -/
theorem landau_zero_count {g : ℂ → ℂ} {c : ℂ} {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hg : AnalyticOnNhd ℂ g (closedBall c (4 * R))) (hgc : g c ≠ 0)
    (hbd : ∀ z ∈ sphere c (4 * R), ‖g z‖ ≤ Real.exp M * ‖g c‖) :
    ((∑ᶠ u, divisor g (closedBall c (2 * R)) u : ℤ) : ℝ) ≤ M / Real.log 2 := by
  set f : ℂ → ℂ := (g c)⁻¹ • g with hf
  have h4 : |4 * R| = 4 * R := abs_of_pos (by positivity)
  have h2 : |2 * R| = 2 * R := abs_of_pos (by positivity)
  have hfa : AnalyticOnNhd ℂ f (closedBall c |4 * R|) := by
    rw [h4]; exact fun x hx => (hg x hx).const_smul
  have hfc : f c = 1 := by simp [f, hgc]
  have h := AnalyticOnNhd.sum_divisor_le (r := 2 * R) (R := 4 * R) (M := Real.exp M)
    (by rw [h2]; positivity) (by rw [h2, h4]; linarith) (Real.one_le_exp hM) hfa
    (by rw [hfc]; exact one_ne_zero)
    (by
      intro z hz
      rw [h4] at hz
      simp only [f, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv]
      rw [inv_mul_le_iff₀ (norm_pos_iff.mpr hgc), mul_comm]
      exact hbd z hz)
  rw [h2, divisor_const_smul (inv_ne_zero hgc), hfc, norm_one, div_one, Real.log_exp,
    show 4 * R / (2 * R) = 2 by field_simp; norm_num] at h
  exact h

end PsiQ2
