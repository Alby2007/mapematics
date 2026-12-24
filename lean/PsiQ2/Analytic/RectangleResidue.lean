import PsiQ2.Analytic.Perron

/-!
# The residue lemma for rectangles (Brief 84, WS3)

The contour-shift tool of the Siegel–Walfisz route (GSM 203, the shifts of the proofs of
Theorem 5.1, book p. 85, and Theorem 11.3, pp. 114–115): the boundary integral over a
rectangle of a function that is holomorphic apart from finitely many poles with explicit
principal parts is `2πi` times the sum of the residues.

## Conventions

- `rectBoundary f z w` is mathlib's boundary expression from
  `Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable`, verbatim: for
  `z` the lower-left and `w` the upper-right corner it is the counter-clockwise contour
  integral.
- **Principal parts are explicit finite sums.** `principalPart P J c s` is
  `Σ_{p ∈ P} Σ_{1 ≤ j ≤ J} c(p, j) (s - p)^{-j}`; the residue at `p` is `c(p, 1)`. A
  function with poles is supplied as `principalPart P J c + h`, with `h` continuous on the
  closed rectangle and complex differentiable on its interior off a countable set. No
  general residue theorem or meromorphic-function API is used.
- `rectBoundary_shift` restates the lemma in the `(2π)⁻¹ ∫ dt` normalisation of
  `perronMean` (Brief 61), the form the later contour shifts use.

## The proof

- **Simple pole** (`rectBoundary_inv_sub`): translate to the origin and compute the four
  sides by real FTC; the logarithmic parts cancel and the `arctan` parts pair to `2π` by
  `arctan u + arctan u⁻¹ = ±π/2`. This generalises the computation of the frozen
  `perron_boundary_inv` to any rectangle and any interior pole;
  `perron_boundary_inv_of_rectBoundary` recovers it as a consistency check.
- **Poles of order `j ≥ 2`** (`rectBoundary_pow_inv_sub`): `(s - p)^{-j}` has the
  primitive `-(s - p)^{1-j}/(j - 1)` on the edges, and a function with a primitive on the
  edges has zero boundary integral (`rectBoundary_eq_zero_of_primitive`).
- **The holomorphic part**: mathlib's Cauchy–Goursat theorem for rectangles.

Nothing is adapted from an external formalisation. Unconditional: complex analysis of
explicit functions; nothing here is about primes.
-/

namespace PsiQ2
open Complex Real Set MeasureTheory
open scoped Interval

/-- The boundary integral of `f` over the rectangle with opposite corners `z` and `w`, in
mathlib's convention (`Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable`):
bottom edge left to right, minus the top edge left to right, plus `I` times the right edge
upwards, minus `I` times the left edge upwards. For `z.re < w.re`, `z.im < w.im` this is
the counter-clockwise contour integral. -/
noncomputable def rectBoundary (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
    I • (∫ y : ℝ in z.im..w.im, f (w.re + y * I)) - I • (∫ y : ℝ in z.im..w.im, f (z.re + y * I))

/-- `∫_a^b x/(x² + c²) dx = (log(b² + c²) - log(a² + c²))/2` for `c ≠ 0`. -/
theorem rr_log_ftc (a b c : ℝ) (hc : c ≠ 0) :
    ∫ x in a..b, x / (x ^ 2 + c ^ 2) = (Real.log (b ^ 2 + c ^ 2) - Real.log (a ^ 2 + c ^ 2)) / 2 := by
  have hpos : ∀ x : ℝ, 0 < x ^ 2 + c ^ 2 := fun x => by positivity
  have hder : ∀ x ∈ uIcc a b, HasDerivAt (fun x : ℝ => Real.log (x ^ 2 + c ^ 2) / 2)
      (x / (x ^ 2 + c ^ 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 + c ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const (c ^ 2)
    have h2 := (h1.log (hpos x).ne').div_const 2
    convert h2 using 1
    field_simp
  have hcont : Continuous fun x : ℝ => x / (x ^ 2 + c ^ 2) :=
    continuous_id.div ((continuous_pow 2).add continuous_const) (fun x => (hpos x).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable _ _)]
  ring

/-- The horizontal side: `∫_a^b (x + iy)⁻¹ dx`, for `y ≠ 0`. -/
theorem rr_horizontal (a b y : ℝ) (hy : y ≠ 0) :
    ∫ x in a..b, ((x:ℂ) + y * I)⁻¹
      = (((Real.log (b ^ 2 + y ^ 2) - Real.log (a ^ 2 + y ^ 2)) / 2 : ℝ) : ℂ)
        - I * ((Real.arctan (b / y) - Real.arctan (a / y) : ℝ) : ℂ) := by
  have hpos : ∀ x : ℝ, 0 < x ^ 2 + y ^ 2 := fun x => by positivity
  have hpt : ∀ x : ℝ, ((x:ℂ) + y * I)⁻¹
      = ((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) - I * ((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) := by
    intro x
    have hne : ((x:ℂ) + y * I) ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this; exact hy this
    have hq : (x:ℂ) ^ 2 + (y:ℂ) ^ 2 ≠ 0 := by
      have : ((x ^ 2 + y ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hpos x).ne'
      simpa using this
    apply inv_eq_of_mul_eq_one_right
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  have hc1 : Continuous fun x : ℝ => x / (x ^ 2 + y ^ 2) :=
    continuous_id.div ((continuous_pow 2).add continuous_const) (fun x => (hpos x).ne')
  have hc2 : Continuous fun x : ℝ => y / (x ^ 2 + y ^ 2) :=
    continuous_const.div ((continuous_pow 2).add continuous_const) (fun x => (hpos x).ne')
  have i1 : IntervalIntegrable (fun x : ℝ => ((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ)) volume a b := by
    exact (Complex.continuous_ofReal.comp hc1).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x : ℝ => I * ((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ)) volume a b := by
    exact (continuous_const.mul (Complex.continuous_ofReal.comp hc2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr (fun x _ => hpt x), intervalIntegral.integral_sub i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, rr_log_ftc a b y hy, perron_arctan_ftc a b y hy]

/-- The vertical side: `∫_c^d (σ + it)⁻¹ dt`, for `σ ≠ 0`. -/
theorem rr_vertical (c d σ : ℝ) (hσ : σ ≠ 0) :
    ∫ t in c..d, ((σ:ℂ) + t * I)⁻¹
      = ((Real.arctan (d / σ) - Real.arctan (c / σ) : ℝ) : ℂ)
        - I * (((Real.log (d ^ 2 + σ ^ 2) - Real.log (c ^ 2 + σ ^ 2)) / 2 : ℝ) : ℂ) := by
  have hpos : ∀ t : ℝ, 0 < t ^ 2 + σ ^ 2 := fun t => by positivity
  have hpt : ∀ t : ℝ, ((σ:ℂ) + t * I)⁻¹
      = ((σ / (t ^ 2 + σ ^ 2) : ℝ) : ℂ) - I * ((t / (t ^ 2 + σ ^ 2) : ℝ) : ℂ) := by
    intro t
    have hne : ((σ:ℂ) + t * I) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; exact hσ this
    have hq : (t:ℂ) ^ 2 + (σ:ℂ) ^ 2 ≠ 0 := by
      have : ((t ^ 2 + σ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hpos t).ne'
      simpa using this
    apply inv_eq_of_mul_eq_one_right
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  have hc1 : Continuous fun t : ℝ => σ / (t ^ 2 + σ ^ 2) :=
    continuous_const.div ((continuous_pow 2).add continuous_const) (fun t => (hpos t).ne')
  have hc2 : Continuous fun t : ℝ => t / (t ^ 2 + σ ^ 2) :=
    continuous_id.div ((continuous_pow 2).add continuous_const) (fun t => (hpos t).ne')
  have i1 : IntervalIntegrable (fun t : ℝ => ((σ / (t ^ 2 + σ ^ 2) : ℝ) : ℂ)) volume c d := by
    exact (Complex.continuous_ofReal.comp hc1).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t : ℝ => I * ((t / (t ^ 2 + σ ^ 2) : ℝ) : ℂ)) volume c d := by
    exact (continuous_const.mul (Complex.continuous_ofReal.comp hc2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr (fun t _ => hpt t), intervalIntegral.integral_sub i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, rr_log_ftc c d σ hσ, perron_arctan_ftc c d σ hσ]

/-- The four `arctan` pairings of the simple-pole computation. -/
theorem rr_arctan_sum (a b c d : ℝ) (ha : a < 0) (hb : 0 < b) (hc : c < 0) (hd : 0 < d) :
    -(Real.arctan (b / c) - Real.arctan (a / c)) + (Real.arctan (b / d) - Real.arctan (a / d))
      + (Real.arctan (d / b) - Real.arctan (c / b))
      - (Real.arctan (d / a) - Real.arctan (c / a)) = 2 * Real.pi := by
  have e1 : Real.arctan (d / b) = Real.pi / 2 - Real.arctan (b / d) := by
    rw [show d / b = (b / d)⁻¹ by rw [inv_div], Real.arctan_inv_of_pos (div_pos hb hd)]
  have e2 : Real.arctan (c / b) = -(Real.pi / 2) - Real.arctan (b / c) := by
    rw [show c / b = (b / c)⁻¹ by rw [inv_div], Real.arctan_inv_of_neg (div_neg_of_pos_of_neg hb hc)]
  have e3 : Real.arctan (d / a) = -(Real.pi / 2) - Real.arctan (a / d) := by
    rw [show d / a = (a / d)⁻¹ by rw [inv_div], Real.arctan_inv_of_neg (div_neg_of_neg_of_pos ha hd)]
  have e4 : Real.arctan (c / a) = Real.pi / 2 - Real.arctan (a / c) := by
    rw [show c / a = (a / c)⁻¹ by rw [inv_div], Real.arctan_inv_of_pos (div_pos_of_neg_of_neg ha hc)]
  rw [e1, e2, e3, e4]
  ring

/-- **The simple pole at the origin.** For `a < 0 < b` and `c < 0 < d`, the boundary
integral of `s⁻¹` over `[a, b] × [c, d]` is `2πi`. -/
theorem rr_boundary_inv_origin (a b c d : ℝ) (ha : a < 0) (hb : 0 < b) (hc : c < 0)
    (hd : 0 < d) :
    (∫ x in a..b, ((x:ℂ) + c * I)⁻¹) - (∫ x in a..b, ((x:ℂ) + d * I)⁻¹)
      + I • (∫ t in c..d, ((b:ℂ) + t * I)⁻¹) - I • (∫ t in c..d, ((a:ℂ) + t * I)⁻¹)
      = 2 * Real.pi * I := by
  rw [rr_horizontal a b c hc.ne, rr_horizontal a b d hd.ne', rr_vertical c d b hb.ne',
    rr_vertical c d a ha.ne]
  have hsum := rr_arctan_sum a b c d ha hb hc hd
  apply Complex.ext
  · simp [Complex.mul_re, Complex.mul_im]
    ring_nf
  · simp [Complex.mul_re, Complex.mul_im]
    linarith

/-- A point strictly inside the rectangle spanned by `z` and `w` (with `z` the lower-left
corner). -/
def InOpenRect (z w p : ℂ) : Prop :=
  z.re < p.re ∧ p.re < w.re ∧ z.im < p.im ∧ p.im < w.im

theorem rr_horiz_shift (a b y : ℝ) (p : ℂ) (g : ℂ → ℂ) :
    ∫ x : ℝ in a..b, g ((x:ℂ) + y * I - p)
      = ∫ u : ℝ in (a - p.re)..(b - p.re), g ((u:ℂ) + ((y - p.im : ℝ) : ℂ) * I) := by
  rw [← intervalIntegral.integral_comp_sub_right
    (fun u : ℝ => g ((u:ℂ) + ((y - p.im : ℝ) : ℂ) * I)) p.re]
  apply intervalIntegral.integral_congr
  intro x _
  simp only
  congr 1
  apply Complex.ext <;> simp

theorem rr_vert_shift (c d σ : ℝ) (p : ℂ) (g : ℂ → ℂ) :
    ∫ y : ℝ in c..d, g ((σ:ℂ) + y * I - p)
      = ∫ t : ℝ in (c - p.im)..(d - p.im), g (((σ - p.re : ℝ) : ℂ) + (t:ℂ) * I) := by
  rw [← intervalIntegral.integral_comp_sub_right
    (fun t : ℝ => g (((σ - p.re : ℝ) : ℂ) + (t:ℂ) * I)) p.im]
  apply intervalIntegral.integral_congr
  intro y _
  simp only
  congr 1
  apply Complex.ext <;> simp

/-- **The simple pole.** For `p` strictly inside the rectangle, the boundary integral of
`(s - p)⁻¹` is `2πi`. -/
theorem rectBoundary_inv_sub (z w p : ℂ) (hp : InOpenRect z w p) :
    rectBoundary (fun s => (s - p)⁻¹) z w = 2 * Real.pi * I := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  unfold rectBoundary
  rw [rr_horiz_shift z.re w.re z.im p (fun s => s⁻¹), rr_horiz_shift z.re w.re w.im p (fun s => s⁻¹),
    rr_vert_shift z.im w.im w.re p (fun s => s⁻¹), rr_vert_shift z.im w.im z.re p (fun s => s⁻¹)]
  exact rr_boundary_inv_origin _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith)

/-! ### Functions with a primitive on the edges -/

/-- `s` lies on the boundary of the rectangle spanned by `z` and `w`. -/
def OnRectEdge (z w s : ℂ) : Prop :=
  (s.re ∈ uIcc z.re w.re ∧ (s.im = z.im ∨ s.im = w.im)) ∨
    (s.im ∈ uIcc z.im w.im ∧ (s.re = z.re ∨ s.re = w.re))

theorem rr_hasDerivAt_horiz (F : ℂ → ℂ) (g : ℂ → ℂ) (x y : ℝ)
    (hF : HasDerivAt F (g ((x:ℂ) + y * I)) ((x:ℂ) + y * I)) :
    HasDerivAt (fun x : ℝ => F ((x:ℂ) + y * I)) (g ((x:ℂ) + y * I)) x :=
  (hF.comp_add_const (x:ℂ) ((y:ℂ) * I)).comp_ofReal

theorem rr_hasDerivAt_vert (F : ℂ → ℂ) (g : ℂ → ℂ) (σ t : ℝ)
    (hF : HasDerivAt F (g ((σ:ℂ) + t * I)) ((σ:ℂ) + t * I)) :
    HasDerivAt (fun t : ℝ => F ((σ:ℂ) + t * I)) (g ((σ:ℂ) + t * I) * I) t := by
  have hlin : HasDerivAt (fun u : ℂ => (σ:ℂ) + u * I) I (t:ℂ) := by
    have h := ((hasDerivAt_id (t:ℂ)).mul_const I).const_add (σ:ℂ)
    simpa using h
  exact (hF.comp (t:ℂ) hlin).comp_ofReal

theorem rr_horiz_integral (F g : ℂ → ℂ) (a b y : ℝ)
    (h : ∀ x ∈ uIcc a b, HasDerivAt F (g ((x:ℂ) + y * I)) ((x:ℂ) + y * I) ∧
      ContinuousAt g ((x:ℂ) + y * I)) :
    ∫ x : ℝ in a..b, g ((x:ℂ) + y * I) = F ((b:ℂ) + y * I) - F ((a:ℂ) + y * I) := by
  have hlin : Continuous fun x : ℝ => (x:ℂ) + y * I := by fun_prop
  have hcont : ContinuousOn (fun x : ℝ => g ((x:ℂ) + y * I)) (uIcc a b) := fun x hx =>
    (ContinuousAt.comp (f := fun x : ℝ => (x:ℂ) + y * I) (h x hx).2 hlin.continuousAt).continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => F ((x:ℂ) + y * I))
    (fun x hx => rr_hasDerivAt_horiz F g x y (h x hx).1) hcont.intervalIntegrable

theorem rr_vert_integral (F g : ℂ → ℂ) (c d σ : ℝ)
    (h : ∀ t ∈ uIcc c d, HasDerivAt F (g ((σ:ℂ) + t * I)) ((σ:ℂ) + t * I) ∧
      ContinuousAt g ((σ:ℂ) + t * I)) :
    I • ∫ t : ℝ in c..d, g ((σ:ℂ) + t * I) = F ((σ:ℂ) + d * I) - F ((σ:ℂ) + c * I) := by
  have hlin : Continuous fun t : ℝ => (σ:ℂ) + t * I := by fun_prop
  have hcont : ContinuousOn (fun t : ℝ => g ((σ:ℂ) + t * I) * I) (uIcc c d) := fun t ht =>
    ((ContinuousAt.comp (f := fun t : ℝ => (σ:ℂ) + t * I) (h t ht).2 hlin.continuousAt).mul continuousAt_const).continuousWithinAt
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => F ((σ:ℂ) + t * I))
    (fun t ht => rr_hasDerivAt_vert F g σ t (h t ht).1) hcont.intervalIntegrable
  rw [intervalIntegral.integral_mul_const] at key
  rw [smul_eq_mul, mul_comm]
  exact key

/-- **A function with a primitive on the edges has zero boundary integral.** -/
theorem rectBoundary_eq_zero_of_primitive (F g : ℂ → ℂ) (z w : ℂ)
    (h : ∀ s, OnRectEdge z w s → HasDerivAt F (g s) s ∧ ContinuousAt g s) :
    rectBoundary g z w = 0 := by
  have hre : ∀ x y : ℝ, ((x:ℂ) + y * I).re = x := fun x y => by simp
  have him : ∀ x y : ℝ, ((x:ℂ) + y * I).im = y := fun x y => by simp
  have hb := rr_horiz_integral F g z.re w.re z.im (fun x hx => h _ (Or.inl
    ⟨by rw [hre]; exact hx, Or.inl (him _ _)⟩))
  have ht := rr_horiz_integral F g z.re w.re w.im (fun x hx => h _ (Or.inl
    ⟨by rw [hre]; exact hx, Or.inr (him _ _)⟩))
  have hr := rr_vert_integral F g z.im w.im w.re (fun t ht => h _ (Or.inr
    ⟨by rw [him]; exact ht, Or.inr (hre _ _)⟩))
  have hl := rr_vert_integral F g z.im w.im z.re (fun t ht => h _ (Or.inr
    ⟨by rw [him]; exact ht, Or.inl (hre _ _)⟩))
  unfold rectBoundary
  rw [hb, ht, hr, hl]
  ring

/-! ### Poles of order at least two -/

theorem OnRectEdge.ne_of_inOpenRect {z w p s : ℂ} (hs : OnRectEdge z w s)
    (hp : InOpenRect z w p) : s ≠ p := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  intro hsp
  subst hsp
  rcases hs with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> linarith

/-- **A pole of order `j ≥ 2` has zero boundary integral**: `(s - p)^{-j}` has the primitive
`-(s - p)^{1-j}/(j - 1)` off `p`. -/
theorem rectBoundary_pow_inv_sub (z w p : ℂ) (hp : InOpenRect z w p) (j : ℕ) (hj : 2 ≤ j) :
    rectBoundary (fun s => ((s - p) ^ j)⁻¹) z w = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have hm0 : (m:ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  apply rectBoundary_eq_zero_of_primitive (fun s => -(m:ℂ)⁻¹ * ((s - p) ^ m)⁻¹)
  intro s hs
  have hsp : s - p ≠ 0 := sub_ne_zero.mpr (hs.ne_of_inOpenRect hp)
  constructor
  · have hc : HasDerivAt (fun s => (s - p) ^ m) ((m:ℂ) * (s - p) ^ (m - 1)) s := by
      have h1 : HasDerivAt (fun x : ℂ => x - p) 1 s := by
        simpa using (hasDerivAt_id s).sub_const p
      have := (hasDerivAt_pow m (s - p)).comp s h1
      rw [mul_one] at this
      exact this
    have hinv := hc.inv (pow_ne_zero m hsp)
    have h2 := hinv.const_mul (-(m:ℂ)⁻¹)
    convert h2 using 1
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    field_simp
    ring
  · exact ((continuousAt_id.sub continuousAt_const).pow (m + 1)).inv₀ (pow_ne_zero _ hsp)

/-! ### Linearity -/

/-- The four edge functions are interval integrable. -/
def RectIntegrable (f : ℂ → ℂ) (z w : ℂ) : Prop :=
  IntervalIntegrable (fun x : ℝ => f ((x:ℂ) + z.im * I)) volume z.re w.re ∧
  IntervalIntegrable (fun x : ℝ => f ((x:ℂ) + w.im * I)) volume z.re w.re ∧
  IntervalIntegrable (fun y : ℝ => f ((w.re:ℂ) + y * I)) volume z.im w.im ∧
  IntervalIntegrable (fun y : ℝ => f ((z.re:ℂ) + y * I)) volume z.im w.im

theorem RectIntegrable.add {f g : ℂ → ℂ} {z w : ℂ} (hf : RectIntegrable f z w)
    (hg : RectIntegrable g z w) : RectIntegrable (fun s => f s + g s) z w :=
  ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, hf.2.2.1.add hg.2.2.1, hf.2.2.2.add hg.2.2.2⟩

theorem RectIntegrable.const_mul {f : ℂ → ℂ} {z w : ℂ} (hf : RectIntegrable f z w) (c : ℂ) :
    RectIntegrable (fun s => c * f s) z w :=
  ⟨hf.1.const_mul c, hf.2.1.const_mul c, hf.2.2.1.const_mul c, hf.2.2.2.const_mul c⟩

theorem rectIntegrable_zero (z w : ℂ) : RectIntegrable (fun _ => 0) z w :=
  ⟨intervalIntegrable_const, intervalIntegrable_const, intervalIntegrable_const,
    intervalIntegrable_const⟩

theorem RectIntegrable.sum {ι : Type*} (S : Finset ι) {f : ι → ℂ → ℂ} {z w : ℂ}
    (hf : ∀ i ∈ S, RectIntegrable (f i) z w) :
    RectIntegrable (fun s => ∑ i ∈ S, f i s) z w := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using rectIntegrable_zero z w
  | insert i S hi ih =>
    have h1 := hf i (Finset.mem_insert_self i S)
    have h2 := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    simpa [Finset.sum_insert hi] using h1.add h2

theorem rectBoundary_add {f g : ℂ → ℂ} {z w : ℂ} (hf : RectIntegrable f z w)
    (hg : RectIntegrable g z w) :
    rectBoundary (fun s => f s + g s) z w = rectBoundary f z w + rectBoundary g z w := by
  unfold rectBoundary
  rw [intervalIntegral.integral_add hf.1 hg.1, intervalIntegral.integral_add hf.2.1 hg.2.1,
    intervalIntegral.integral_add hf.2.2.1 hg.2.2.1,
    intervalIntegral.integral_add hf.2.2.2 hg.2.2.2]
  simp only [smul_eq_mul]
  ring

theorem rectBoundary_const_mul (f : ℂ → ℂ) (z w c : ℂ) :
    rectBoundary (fun s => c * f s) z w = c * rectBoundary f z w := by
  unfold rectBoundary
  simp only [intervalIntegral.integral_const_mul, smul_eq_mul]
  ring

theorem rectBoundary_zero (z w : ℂ) : rectBoundary (fun _ => 0) z w = 0 := by
  unfold rectBoundary
  simp

theorem rectBoundary_sum {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ) (z w : ℂ)
    (hf : ∀ i ∈ S, RectIntegrable (f i) z w) :
    rectBoundary (fun s => ∑ i ∈ S, f i s) z w = ∑ i ∈ S, rectBoundary (f i) z w := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using rectBoundary_zero z w
  | insert i S hi ih =>
    have h1 := hf i (Finset.mem_insert_self i S)
    have hS : ∀ j ∈ S, RectIntegrable (f j) z w := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have h2 := RectIntegrable.sum S hS
    simp only [Finset.sum_insert hi]
    rw [rectBoundary_add h1 h2, ih hS]

/-- A function continuous at every edge point is integrable along the edges. -/
theorem rectIntegrable_of_continuousAt (f : ℂ → ℂ) (z w : ℂ)
    (h : ∀ s, OnRectEdge z w s → ContinuousAt f s) : RectIntegrable f z w := by
  have hre : ∀ x y : ℝ, ((x:ℂ) + y * I).re = x := fun x y => by simp
  have him : ∀ x y : ℝ, ((x:ℂ) + y * I).im = y := fun x y => by simp
  have hH : ∀ y : ℝ, (y = z.im ∨ y = w.im) →
      IntervalIntegrable (fun x : ℝ => f ((x:ℂ) + y * I)) volume z.re w.re := by
    intro y hy
    have hlin : Continuous fun x : ℝ => (x:ℂ) + y * I := by fun_prop
    refine ContinuousOn.intervalIntegrable (fun x hx => ?_)
    have hs : OnRectEdge z w ((x:ℂ) + y * I) := Or.inl ⟨by rw [hre]; exact hx, by rw [him]; exact hy⟩
    exact (ContinuousAt.comp (f := fun x : ℝ => (x:ℂ) + y * I) (h _ hs)
      hlin.continuousAt).continuousWithinAt
  have hV : ∀ σ : ℝ, (σ = z.re ∨ σ = w.re) →
      IntervalIntegrable (fun t : ℝ => f ((σ:ℂ) + t * I)) volume z.im w.im := by
    intro σ hσ
    have hlin : Continuous fun t : ℝ => (σ:ℂ) + t * I := by fun_prop
    refine ContinuousOn.intervalIntegrable (fun t ht => ?_)
    have hs : OnRectEdge z w ((σ:ℂ) + t * I) := Or.inr ⟨by rw [him]; exact ht, by rw [hre]; exact hσ⟩
    exact (ContinuousAt.comp (f := fun t : ℝ => (σ:ℂ) + t * I) (h _ hs)
      hlin.continuousAt).continuousWithinAt
  exact ⟨hH _ (Or.inl rfl), hH _ (Or.inr rfl), hV _ (Or.inr rfl), hV _ (Or.inl rfl)⟩

/-- A function continuous on the closed rectangle is integrable along the edges. -/
theorem rectIntegrable_of_continuousOn (f : ℂ → ℂ) (z w : ℂ)
    (hc : ContinuousOn f ([[z.re, w.re]] ×ℂ [[z.im, w.im]])) : RectIntegrable f z w := by
  have hH : ∀ y : ℝ, y ∈ [[z.im, w.im]] →
      IntervalIntegrable (fun x : ℝ => f ((x:ℂ) + y * I)) volume z.re w.re := by
    intro y hy
    have hlin : Continuous fun x : ℝ => (x:ℂ) + y * I := by fun_prop
    refine ContinuousOn.intervalIntegrable (hc.comp hlin.continuousOn (fun x hx => ?_))
    rw [mem_reProdIm]; simpa using ⟨hx, hy⟩
  have hV : ∀ σ : ℝ, σ ∈ [[z.re, w.re]] →
      IntervalIntegrable (fun t : ℝ => f ((σ:ℂ) + t * I)) volume z.im w.im := by
    intro σ hσ
    have hlin : Continuous fun t : ℝ => (σ:ℂ) + t * I := by fun_prop
    refine ContinuousOn.intervalIntegrable (hc.comp hlin.continuousOn (fun t ht => ?_))
    rw [mem_reProdIm]; simpa using ⟨hσ, ht⟩
  exact ⟨hH _ left_mem_uIcc, hH _ right_mem_uIcc, hV _ right_mem_uIcc, hV _ left_mem_uIcc⟩

/-! ### The residue lemma -/

/-- The principal part `Σ_{p ∈ P} Σ_{1 ≤ j ≤ J} c(p, j) (s - p)^{-j}`. -/
noncomputable def principalPart (P : Finset ℂ) (J : ℕ) (c : ℂ → ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑ p ∈ P, ∑ j ∈ Finset.Icc 1 J, c p j * ((s - p) ^ j)⁻¹

theorem rectIntegrable_pow_inv_sub (z w p : ℂ) (hp : InOpenRect z w p) (j : ℕ) :
    RectIntegrable (fun s => ((s - p) ^ j)⁻¹) z w :=
  rectIntegrable_of_continuousAt _ z w (fun _ hs =>
    ((continuousAt_id.sub continuousAt_const).pow j).inv₀
      (pow_ne_zero _ (sub_ne_zero.mpr (hs.ne_of_inOpenRect hp))))

/-- The boundary integral of one pole's term `c (s - p)^{-j}`. -/
theorem rectBoundary_pole_term (z w p : ℂ) (hp : InOpenRect z w p) (c : ℂ) (j : ℕ)
    (hj : 1 ≤ j) :
    rectBoundary (fun s => c * ((s - p) ^ j)⁻¹) z w
      = if j = 1 then c * (2 * Real.pi * I) else 0 := by
  rw [rectBoundary_const_mul (fun s => ((s - p) ^ j)⁻¹)]
  by_cases h1 : j = 1
  · subst h1
    rw [if_pos rfl]
    simp only [pow_one]
    rw [rectBoundary_inv_sub z w p hp]
  · rw [if_neg h1, rectBoundary_pow_inv_sub z w p hp j (by omega), mul_zero]

theorem rectIntegrable_principalPart (z w : ℂ) (P : Finset ℂ) (hP : ∀ p ∈ P, InOpenRect z w p)
    (J : ℕ) (c : ℂ → ℕ → ℂ) : RectIntegrable (principalPart P J c) z w := by
  unfold principalPart
  refine RectIntegrable.sum P (fun p hp => ?_)
  exact RectIntegrable.sum _ (fun j _ => (rectIntegrable_pow_inv_sub z w p (hP p hp) j).const_mul _)

/-- The boundary integral of a principal part is `2πi` times the sum of the residues. -/
theorem rectBoundary_principalPart (z w : ℂ) (P : Finset ℂ) (hP : ∀ p ∈ P, InOpenRect z w p)
    (J : ℕ) (hJ : 1 ≤ J) (c : ℂ → ℕ → ℂ) :
    rectBoundary (principalPart P J c) z w = 2 * Real.pi * I * ∑ p ∈ P, c p 1 := by
  unfold principalPart
  rw [rectBoundary_sum P _ z w (fun p hp => RectIntegrable.sum _
    (fun j _ => (rectIntegrable_pow_inv_sub z w p (hP p hp) j).const_mul _)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [rectBoundary_sum _ _ z w (fun j _ => (rectIntegrable_pow_inv_sub z w p (hP p hp) j).const_mul _)]
  rw [Finset.sum_congr rfl (fun j hj => rectBoundary_pole_term z w p (hP p hp) (c p j) j
    (Finset.mem_Icc.mp hj).1)]
  rw [Finset.sum_ite_eq' (Finset.Icc 1 J) 1 (fun j => c p j * (2 * Real.pi * I)),
    if_pos (Finset.mem_Icc.mpr ⟨le_rfl, hJ⟩)]
  ring

/-- **The residue lemma for rectangles.** Let `g = principalPart P J c + h`, where the poles
`P` lie strictly inside the rectangle spanned by `z` and `w`, and `h` is continuous on the
closed rectangle and complex differentiable on its interior off a countable set. Then the
boundary integral of `g` is `2πi Σ_{p ∈ P} c(p, 1)`.

Unconditional. The principal parts are explicit finite sums, so no general residue theorem
is needed: the simple pole is computed by real FTC (`rectBoundary_inv_sub`), the higher-order
poles have primitives (`rectBoundary_pow_inv_sub`), and `h` is killed by mathlib's
Cauchy–Goursat theorem for rectangles. -/
theorem rectBoundary_residue (z w : ℂ) (P : Finset ℂ) (hP : ∀ p ∈ P, InOpenRect z w p)
    (J : ℕ) (hJ : 1 ≤ J) (c : ℂ → ℕ → ℂ) (h : ℂ → ℂ) (S : Set ℂ) (hS : S.Countable)
    (hc : ContinuousOn h ([[z.re, w.re]] ×ℂ [[z.im, w.im]]))
    (hd : ∀ x ∈ Ioo (min z.re w.re) (max z.re w.re) ×ℂ Ioo (min z.im w.im) (max z.im w.im) \ S,
      DifferentiableAt ℂ h x) :
    rectBoundary (fun s => principalPart P J c s + h s) z w
      = 2 * Real.pi * I * ∑ p ∈ P, c p 1 := by
  rw [rectBoundary_add (rectIntegrable_principalPart z w P hP J c)
    (rectIntegrable_of_continuousOn h z w hc), rectBoundary_principalPart z w P hP J hJ c]
  have h0 : rectBoundary h z w = 0 :=
    Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable h z w S hS hc hd
  rw [h0, add_zero]

/-- **The shift form.** If the boundary integral over `[β₁, β₂] × [-T, T]` of `g` equals
`2πi R`, then the vertical integral on `Re s = β₂` equals the one on `Re s = β₁`, plus `R`,
plus the two horizontal segments, in the `(2π)⁻¹ ∫ dt` normalisation of `perronMean`. -/
theorem rectBoundary_shift (g : ℂ → ℂ) (β₁ β₂ T : ℝ) (R : ℂ)
    (hB : rectBoundary g ((β₁:ℂ) - T * I) ((β₂:ℂ) + T * I) = 2 * Real.pi * I * R) :
    (∫ t in (-T)..T, g ((β₂:ℂ) + t * I)) / (2 * Real.pi)
      = (∫ t in (-T)..T, g ((β₁:ℂ) + t * I)) / (2 * Real.pi) + R
        + ((∫ x in β₁..β₂, g ((x:ℂ) + T * I)) - (∫ x in β₁..β₂, g ((x:ℂ) - T * I)))
          / (2 * Real.pi * I) := by
  unfold rectBoundary at hB
  have e1 : ((β₁:ℂ) - T * I).re = β₁ := by simp
  have e2 : ((β₁:ℂ) - T * I).im = -T := by simp
  have e3 : ((β₂:ℂ) + T * I).re = β₂ := by simp
  have e4 : ((β₂:ℂ) + T * I).im = T := by simp
  rw [e1, e2, e3, e4] at hB
  have e5 : (fun x : ℝ => g ((x:ℂ) + ((-T : ℝ) : ℂ) * I)) = fun x : ℝ => g ((x:ℂ) - T * I) := by
    funext x; congr 1; push_cast; ring
  rw [e5] at hB
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
  simp only [smul_eq_mul] at hB
  generalize (∫ t in (-T)..T, g ((β₂:ℂ) + t * I)) = V2 at hB ⊢
  generalize (∫ t in (-T)..T, g ((β₁:ℂ) + t * I)) = V1 at hB ⊢
  generalize (∫ x in β₁..β₂, g ((x:ℂ) + T * I)) = Ht at hB ⊢
  generalize (∫ x in β₁..β₂, g ((x:ℂ) - T * I)) = Hb at hB ⊢
  have hq : (Ht - Hb) / I = V2 - V1 - 2 * (Real.pi:ℂ) * R := by
    rw [div_eq_iff hI]
    linear_combination -hB
  have e6 : (Ht - Hb) / (2 * (Real.pi:ℂ) * I) = ((Ht - Hb) / I) / (2 * (Real.pi:ℂ)) := by
    rw [div_div]; ring_nf
  rw [e6, hq]
  field_simp
  ring

/-- The rectangle form reproduces the frozen `perron_boundary_inv` (Brief 61) for the pole
at `0`, as a consistency check of the two conventions. -/
theorem perron_boundary_inv_of_rectBoundary (A α T : ℝ) (hA : 0 < A) (hα : 0 < α)
    (hT : 0 < T) :
    (∫ x in (-A)..α, ((x:ℂ) - T*I)⁻¹) - (∫ x in (-A)..α, ((x:ℂ) + T*I)⁻¹) +
      I • (∫ t in (-T)..T, ((α:ℂ) + t*I)⁻¹) - I • (∫ t in (-T)..T, (((-A:ℝ):ℂ) + t*I)⁻¹)
      = 2*Real.pi*I := by
  have h := rectBoundary_inv_sub (((-A:ℝ):ℂ) - T * I) ((α:ℂ) + T * I) 0
    ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩
  unfold rectBoundary at h
  have e1 : ((((-A:ℝ):ℂ) - T * I)).re = -A := by simp
  have e2 : ((((-A:ℝ):ℂ) - T * I)).im = -T := by simp
  have e3 : ((α:ℂ) + T * I).re = α := by simp
  have e4 : ((α:ℂ) + T * I).im = T := by simp
  rw [e1, e2, e3, e4] at h
  simp only [sub_zero] at h
  have e5 : (fun x : ℝ => ((x:ℂ) + ((-T : ℝ) : ℂ) * I)⁻¹) = fun x : ℝ => ((x:ℂ) - T * I)⁻¹ := by
    funext x; congr 1; push_cast; ring
  rw [e5] at h
  exact h

end PsiQ2
