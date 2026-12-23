import PsiQ2.SophieGermain.LowerBound.SwitchedDistribution
import PsiQ2.SophieGermain.LowerBound.MertensPowerRange
import PsiQ2.SophieGermain.LowerBound.MoebiusPNT

/-!
# The density (6.3) of the switched sequence, upper bound (Brief 75, WS2)

**Conditional file**: the endpoints assume `siegelWalfisz_obligation` (not proved,
ineffective), used only through `theta_nat_bound` (Brief 70) to count primes in short
intervals.

`W_j(x)`, the triple-weighted mass of the switched sequence (`SwitchedDistribution.lean`),
is bounded by `(D_j + η)·2x/log x`, where `D_j` is an explicit **upper Riemann sum** for
the density `δ(B_j)` of [MS2017] (6.3): `D₀ = 23/40` (grid sum `0.574705…`) against
`δ₁(1/1000) ≈ 0.499` (quadrature, §31.3), and `D₁ = 7/5000` (grid sum `0.001391…`) against
`δ₂(1/1000) ⩽ 4.1·10⁻⁵` (`chenDelta2_le`). The route:
* for fixed `p₁, p₂`, the primes `p₃` with `2x + 3 ⩽ p₁p₂p₃ < 4x + 3` lie in a short
  interval `((2x + 2)/q, (4x + 2)/q]`, `q = p₁p₂ ⩽ x^{7/10}`, and number at most
  `(1 + η)(2x/q)/log(x/q)` (`fiberCount_le`, from the θ-form of the Prime Number Theorem);
* the pairs `(p₁, p₂)` are covered by boxes `[x^{aᵢ}, x^{aᵢ₊₁}) × [x^{bₖ}, x^{bₖ₊₁})` of
  a grid of mesh `1/200`, and on each box `log(x/q) ⩾ (1 − aᵢ₊₁ − bₖ₊₁) log x`;
* on each piece `Σ 1/p ⩽ log(aᵢ₊₁/aᵢ) + η ⩽ aᵢ₊₁/aᵢ − 1 + η` (Brief 74's
  `sum_primesRange_inv_pred_bounds`);
* the grid sums are certified as rationals.

Only an upper bound is proved, with an explicit `D_j` in place of `δ(B_j)` (a deviation
from the brief's statement, recorded in §32.3); the margin absorbs the difference.
-/

namespace PsiQ2.SwitchedMass

open Finset Filter Real PsiQ2.SwitchedDistribution PsiQ2.MertensPowerRange

/-! ### Primes in short intervals, from the θ-form of the Prime Number Theorem -/

/-- `θ(B) − θ(A) = Σ_{A < p ⩽ B} log p`. -/
theorem theta_sub_theta (A B : ℕ) (hAB : A ≤ B) :
    Chebyshev.theta B - Chebyshev.theta A = ∑ p ∈ (Ioc A B).filter Nat.Prime, Real.log p := by
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log,
    Nat.primesLE_eq_filter_Ioc_zero, Nat.primesLE_eq_filter_Ioc_zero, sub_eq_iff_eq_add',
    ← Finset.sum_union]
  · congr 1
    rw [← Finset.filter_union, Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le A) hAB]
  · exact Finset.disjoint_filter_filter (Finset.Ioc_disjoint_Ioc_of_le le_rfl)

/-- **The prime count in `(A, B]`**: from `|θ(N) − N| ⩽ C·N/log N`,
`#{A < p ⩽ B} · log A ⩽ (B − A) + 2C·B/log A`. -/
theorem primeCount_Ioc_le (hSW : siegelWalfisz_obligation) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A B : ℕ, 2 ≤ A → A ≤ B →
      (((Ioc A B).filter Nat.Prime).card : ℝ) * Real.log A ≤
        ((B : ℝ) - A) + 2 * C * B / Real.log A := by
  obtain ⟨C₀, hC₀⟩ := MoebiusPNT.theta_nat_bound hSW 1 one_pos
  refine ⟨|C₀|, abs_nonneg _, fun A B hA hAB => ?_⟩
  have hA1 : (1 : ℝ) < A := by exact_mod_cast (by omega : 1 < A)
  have hlA : 0 < Real.log A := Real.log_pos hA1
  have hAB' : (A : ℝ) ≤ B := by exact_mod_cast hAB
  have hlAB : Real.log A ≤ Real.log B := Real.log_le_log (by linarith) hAB'
  have hlB : 0 < Real.log B := by linarith
  have hB := hC₀ B (hA.trans hAB)
  have hA' := hC₀ A hA
  rw [Real.rpow_one] at hB hA'
  have hsum : (((Ioc A B).filter Nat.Prime).card : ℝ) * Real.log A ≤
      Chebyshev.theta B - Chebyshev.theta A := by
    rw [theta_sub_theta A B hAB, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    rw [Nat.cast_one, one_mul]
    exact Real.log_le_log (by linarith) (by exact_mod_cast hp.1.1.le)
  have h1 : Chebyshev.theta B ≤ B + |C₀| * B / Real.log B := by
    have := (abs_le.mp hB).2
    have hc : C₀ * B / Real.log B ≤ |C₀| * B / Real.log B := by
      apply div_le_div_of_nonneg_right _ hlB.le
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    linarith
  have h2 : (A : ℝ) - |C₀| * A / Real.log A ≤ Chebyshev.theta A := by
    have := (abs_le.mp hA').1
    have hc : C₀ * A / Real.log A ≤ |C₀| * A / Real.log A := by
      apply div_le_div_of_nonneg_right _ hlA.le
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    linarith
  have h3 : |C₀| * B / Real.log B ≤ |C₀| * B / Real.log A :=
    div_le_div_of_nonneg_left (by positivity) hlA hlAB
  have h4 : |C₀| * A / Real.log A ≤ |C₀| * B / Real.log A := by
    apply div_le_div_of_nonneg_right _ hlA.le
    exact mul_le_mul_of_nonneg_left hAB' (abs_nonneg _)
  have h5 : 2 * |C₀| * B / Real.log A = |C₀| * B / Real.log A + |C₀| * B / Real.log A := by
    ring
  linarith

/-- `x^{3/10} ⩽ x/q` for `q ⩽ x^{7/10}`. -/
theorem rpow_le_div_of_le {x q : ℝ} (hx : 0 < x) (hq : 0 < q) (hqx : q ≤ x ^ ((7 : ℝ) / 10)) :
    x ^ ((3 : ℝ) / 10) ≤ x / q := by
  rw [le_div_iff₀ hq]
  calc x ^ ((3 : ℝ) / 10) * q ≤ x ^ ((3 : ℝ) / 10) * x ^ ((7 : ℝ) / 10) :=
        mul_le_mul_of_nonneg_left hqx (by positivity)
    _ = x := by rw [← Real.rpow_add hx]; norm_num

/-- **The fibre count**: for every `η > 0`, eventually in `x`, for every `q ⩽ x^{7/10}`, the
primes `p₃` with `2x + 3 ⩽ q·p₃ < 4x + 3`, that is `p₃ ∈ ((2x + 2)/q, (4x + 2)/q]`, number at
most `(1 + η)(2x/q)/log(x/q)`. -/
theorem fiberCount_le (hSW : siegelWalfisz_obligation) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (x : ℝ) ^ ((7 : ℝ) / 10) →
      (((Ioc ((2 * x + 2) / q) ((4 * x + 2) / q)).filter Nat.Prime).card : ℝ) ≤
        (1 + η) * (2 * x / q) / Real.log (x / q) := by
  obtain ⟨C, hC0, hC⟩ := primeCount_Ioc_le hSW
  have hpow : Tendsto (fun x : ℕ => (x : ℝ) ^ ((3 : ℝ) / 10)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hpow.eventually_ge_atTop (max 2 (1 / η)),
    hlog.eventually_ge_atTop (40 * C / η + 1), eventually_ge_atTop 1] with x hxp hxl hx1 q hq hqx
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hxq := rpow_le_div_of_le hx0 hq0 hqx
  have hx2 : (2 : ℝ) ≤ x ^ ((3 : ℝ) / 10) := (le_max_left _ _).trans hxp
  have hxη : 1 / η ≤ x ^ ((3 : ℝ) / 10) := (le_max_right _ _).trans hxp
  -- the endpoints
  set A := (2 * x + 2) / q with hAdef
  set B := (4 * x + 2) / q with hBdef
  have hAr : (2 * (x : ℝ) + 2) / q - 1 ≤ A := by
    have h := Nat.lt_div_mul_add (a := 2 * x + 2) (b := q) hq
    have h' : ((2 * x + 2 : ℕ) : ℝ) < (((2 * x + 2) / q * q + q : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    rw [div_sub_one hq0.ne', div_le_iff₀ hq0]
    linarith
  have hBr : (B : ℝ) ≤ (4 * (x : ℝ) + 2) / q := by
    have := Nat.cast_div_le (m := 4 * x + 2) (n := q) (α := ℝ)
    push_cast at this
    exact this
  have hqx' : (q : ℝ) ≤ x := by
    have h1 : (x : ℝ) ^ ((7 : ℝ) / 10) ≤ x ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx1) (by norm_num)
    rw [Real.rpow_one] at h1
    linarith
  have hAx : (x : ℝ) / q ≤ A := by
    have : (x : ℝ) / q ≤ (2 * (x : ℝ) + 2) / q - 1 := by
      rw [div_sub_one hq0.ne']
      exact div_le_div_of_nonneg_right (by linarith) hq0.le
    linarith
  have hA2 : 2 ≤ A := by
    have : (2 : ℝ) ≤ A := by linarith
    exact_mod_cast this
  have hAB : A ≤ B := Nat.div_le_div_right (by omega)
  -- the logarithms
  set L := Real.log ((x : ℝ) / q) with hLdef
  have hL : (3 / 10) * Real.log x ≤ L := by
    have h := Real.log_le_log (by positivity) hxq
    rwa [Real.log_rpow hx0] at h
  have hlx : 0 < Real.log x := by
    have : (40 * C / η) ≥ 0 := by positivity
    linarith
  have hL0 : 0 < L := by nlinarith
  have hLA : L ≤ Real.log A := Real.log_le_log (by positivity) hAx
  have hlA : 0 < Real.log A := by linarith
  have hcount := hC A B hA2 hAB
  -- the bound
  have hnum0 : 0 ≤ ((B : ℝ) - A) + 2 * C * B / Real.log A := by
    have : (A : ℝ) ≤ B := by exact_mod_cast hAB
    have : 0 ≤ 2 * C * B / Real.log A := by positivity
    linarith
  have hcard : (((Ioc A B).filter Nat.Prime).card : ℝ) ≤
      (((B : ℝ) - A) + 2 * C * B / Real.log A) / L := by
    rw [le_div_iff₀ hL0]
    calc _ ≤ (((Ioc A B).filter Nat.Prime).card : ℝ) * Real.log A :=
          mul_le_mul_of_nonneg_left hLA (by positivity)
      _ ≤ _ := hcount
  refine hcard.trans ?_
  rw [div_le_div_iff_of_pos_right hL0]
  have hBA : (B : ℝ) - A ≤ 2 * x / q + 1 := by
    have : (4 * (x : ℝ) + 2) / q - ((2 * (x : ℝ) + 2) / q - 1) = 2 * x / q + 1 := by
      field_simp; ring
    linarith
  have hCB : 2 * C * B / Real.log A ≤ 2 * C * (6 * x / q) / L := by
    have hB6 : (B : ℝ) ≤ 6 * x / q := by
      refine hBr.trans (div_le_div_of_nonneg_right ?_ hq0.le)
      have : (1 : ℝ) ≤ x := by exact_mod_cast hx1
      linarith
    calc 2 * C * B / Real.log A ≤ 2 * C * (6 * x / q) / Real.log A := by
          apply div_le_div_of_nonneg_right _ hlA.le
          exact mul_le_mul_of_nonneg_left hB6 (by positivity)
      _ ≤ 2 * C * (6 * x / q) / L := div_le_div_of_nonneg_left (by positivity) hL0 hLA
  -- `1 ⩽ (η/2)(2x/q)` and `12Cx/(qL) ⩽ (η/2)(2x/q)`
  have h1 : 1 ≤ η / 2 * (2 * x / q) := by
    have hq1 : (q : ℝ) * (1 / η) ≤ q * (x / q) :=
      mul_le_mul_of_nonneg_left (hxη.trans hxq) hq0.le
    have : (q : ℝ) * (x / q) = x := by field_simp
    rw [this] at hq1
    have : η / 2 * (2 * x / q) = η * x / q := by ring
    rw [this, le_div_iff₀ hq0]
    have := mul_le_mul_of_nonneg_left hq1 hη.le
    have e : η * ((q : ℝ) * (1 / η)) = q := by field_simp
    rw [e] at this
    linarith
  have h2 : 2 * C * (6 * x / q) / L ≤ η / 2 * (2 * x / q) := by
    rw [div_le_iff₀ hL0]
    have hLbig : 40 * C / η ≤ L * (10 / 3) := by nlinarith
    have hC' : 12 * C ≤ η * L := by
      have := (div_le_iff₀ hη).mp (by linarith : 40 * C / η ≤ L * (10 / 3))
      nlinarith
    have hxq0 : 0 ≤ (x : ℝ) / q := by positivity
    have e1 : 2 * C * (6 * x / q) = 12 * C * (x / q) := by ring
    have e2 : η / 2 * (2 * x / q) * L = η * L * (x / q) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right hC' hxq0
  nlinarith

/-! ### The triples as a set, and their fibres over `(p₁, p₂)` -/

/-- The triples of `T_j` with product in `[2x + 3, 4x + 3)`. -/
noncomputable def tripleSet (j : Fin 2) (x : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (switchedValues x).biUnion (switchedTriples j x)

theorem prod_eq_of_mem {j : Fin 2} {x m : ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ switchedTriples j x m) :
    t.1 * t.2.1 * t.2.2 = m ∧ t.2.2.Prime := by
  obtain ⟨p₁, p₂, p₃⟩ := t
  fin_cases j
  · obtain ⟨-, -, h3, h4, -⟩ := mem_switchedTriples_zero.mp ht; exact ⟨h4, h3⟩
  · obtain ⟨-, -, h3, h4, -⟩ := mem_switchedTriples_one.mp ht; exact ⟨h4, h3⟩

theorem switchedW_eq_card (j : Fin 2) (x : ℕ) : switchedW j x = (tripleSet j x).card := by
  unfold switchedW tripleSet switchedA
  rw [card_biUnion]
  intro m _ m' _ hmm'
  simp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro t ht ht'
  exact hmm' ((prod_eq_of_mem ht).1.symm.trans (prod_eq_of_mem ht').1)

/-- The fibre over `(p₁, p₂)`: the primes `p₃ ∈ ((2x + 2)/q, (4x + 2)/q]`, `q = p₁p₂`. -/
def fiberPrimes (x q : ℕ) : Finset ℕ := (Ioc ((2 * x + 2) / q) ((4 * x + 2) / q)).filter Nat.Prime

theorem mem_fiber {j : Fin 2} {x : ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ tripleSet j x)
    (hq : 0 < t.1 * t.2.1) : t.2.2 ∈ fiberPrimes x (t.1 * t.2.1) := by
  obtain ⟨m, hm, htm⟩ := Finset.mem_biUnion.mp ht
  obtain ⟨hprod, hp3⟩ := prod_eq_of_mem htm
  rw [switchedValues, Finset.mem_Ico] at hm
  rw [fiberPrimes, Finset.mem_filter, Finset.mem_Ioc]
  refine ⟨⟨?_, ?_⟩, hp3⟩
  · rw [Nat.div_lt_iff_lt_mul hq]; rw [mul_comm] at hprod; nlinarith
  · rw [Nat.le_div_iff_mul_le hq]; rw [mul_comm] at hprod; omega

/-! ### Grids, pieces and the cover -/

/-- The piece `[x^{c i}, x^{c (i+1)})` of a grid `c`. -/
noncomputable def piece (c : ℕ → ℝ) (x i : ℕ) : Finset ℕ :=
  primesRange ((x : ℝ) ^ c i) ((x : ℝ) ^ c (i + 1))

/-- A prime in `[x^{c 0}, x^{c n})` lies in one of the `n` pieces. -/
theorem exists_mem_piece (c : ℕ → ℝ) {x p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, (x : ℝ) ^ c 0 ≤ p → (p : ℝ) < (x : ℝ) ^ c n → ∃ i ∈ range n, p ∈ piece c x i := by
  intro n
  induction n with
  | zero => intro h1 h2; exact absurd h2 (not_lt.mpr h1)
  | succ n ih =>
    intro h1 h2
    rcases lt_or_ge (p : ℝ) ((x : ℝ) ^ c n) with h | h
    · obtain ⟨i, hi, hp'⟩ := ih h1 h
      exact ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)), hp'⟩
    · exact ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), mem_primesRange.mpr ⟨hp, h, h2⟩⟩

/-- **The cover bound**: if every triple has `p₁` in a column piece `i < n` and `p₂` in a row
piece `k < K i`, then `W_j` is at most the sum over the boxes of the fibre counts. -/
theorem switchedW_le_boxes (j : Fin 2) (x : ℕ) (a b : ℕ → ℝ) (n : ℕ) (K : ℕ → ℕ)
    (hcov : ∀ t ∈ tripleSet j x, ∃ i ∈ range n, ∃ k ∈ range (K i),
      t.1 ∈ piece a x i ∧ t.2.1 ∈ piece b x k) :
    (switchedW j x : ℝ) ≤ ∑ i ∈ range n, ∑ k ∈ range (K i), ∑ p₁ ∈ piece a x i,
      ∑ p₂ ∈ piece b x k, ((fiberPrimes x (p₁ * p₂)).card : ℝ) := by
  rw [switchedW_eq_card]
  have hsub : tripleSet j x ⊆ (range n).biUnion fun i => (range (K i)).biUnion fun k =>
      (piece a x i).biUnion fun p₁ => (piece b x k).biUnion fun p₂ =>
        (fiberPrimes x (p₁ * p₂)).image fun p₃ => (p₁, p₂, p₃) := by
    intro t ht
    obtain ⟨i, hi, k, hk, h1, h2⟩ := hcov t ht
    have hp1 := (mem_primesRange.mp h1).1
    have hp2 := (mem_primesRange.mp h2).1
    simp only [Finset.mem_biUnion, Finset.mem_image]
    exact ⟨i, hi, k, hk, t.1, h1, t.2.1, h2, t.2.2,
      mem_fiber ht (Nat.mul_pos hp1.pos hp2.pos), rfl⟩
  have hlem : ∀ {ι α : Type} [DecidableEq α] (s : Finset ι) (t : ι → Finset α),
      (((s.biUnion t).card : ℕ) : ℝ) ≤ ∑ i ∈ s, ((t i).card : ℝ) := by
    intro ι α _ s t
    exact_mod_cast Finset.card_biUnion_le
  calc ((tripleSet j x).card : ℝ) ≤ _ := Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ ≤ _ := hlem _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => (hlem _ _).trans <|
        Finset.sum_le_sum fun k _ => (hlem _ _).trans <|
        Finset.sum_le_sum fun p₁ _ => (hlem _ _).trans <|
        Finset.sum_le_sum fun p₂ _ => Nat.cast_le.mpr Finset.card_image_le

/-! ### One box -/

/-- On a box with `a' + b' ⩽ 7/10`, each fibre count is at most
`(1 + η)·(2x/log x)·(1/(p₁p₂))/(1 − a' − b')`. -/
theorem fiber_le_box (hSW : siegelWalfisz_obligation) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, ∀ a' b' : ℝ, 0 ≤ a' → 0 ≤ b' → a' + b' ≤ 7 / 10 → ∀ p₁ p₂ : ℕ,
      p₁.Prime → p₂.Prime → (p₁ : ℝ) < (x : ℝ) ^ a' → (p₂ : ℝ) < (x : ℝ) ^ b' →
      ((fiberPrimes x (p₁ * p₂)).card : ℝ) ≤
        (1 + η) * (2 * x / Real.log x) * (1 / ((p₁ : ℝ) * p₂)) / (1 - a' - b') := by
  filter_upwards [fiberCount_le hSW hη, eventually_ge_atTop 2] with x hx hx2 a' b' ha' hb' hab
    p₁ p₂ hp1 hp2 h1 h2
  have hx1 : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
  have hx0 : (0 : ℝ) < x := by linarith
  have hq1 : 1 ≤ p₁ * p₂ := Nat.mul_pos hp1.pos hp2.pos
  have hq0 : (0 : ℝ) < (p₁ : ℝ) * p₂ := by
    have := hp1.pos; have := hp2.pos; positivity
  have hqlt : ((p₁ * p₂ : ℕ) : ℝ) < (x : ℝ) ^ (a' + b') := by
    push_cast
    rw [Real.rpow_add hx0]
    exact mul_lt_mul'' h1 h2 (by positivity) (by positivity)
  have hqx : ((p₁ * p₂ : ℕ) : ℝ) ≤ (x : ℝ) ^ ((7 : ℝ) / 10) :=
    hqlt.le.trans (Real.rpow_le_rpow_of_exponent_le hx1.le hab)
  have hc : 0 < 1 - a' - b' := by linarith
  have hlx : 0 < Real.log x := Real.log_pos hx1
  have hfib := hx (p₁ * p₂) hq1 hqx
  -- `log(x/q) ⩾ (1 − a' − b') log x`
  have hlog : (1 - a' - b') * Real.log x ≤ Real.log ((x : ℝ) / ((p₁ * p₂ : ℕ) : ℝ)) := by
    have hq0' : (0 : ℝ) < ((p₁ * p₂ : ℕ) : ℝ) := by push_cast; exact hq0
    rw [Real.log_div hx0.ne' hq0'.ne']
    have := Real.log_lt_log hq0' hqlt
    rw [Real.log_rpow hx0] at this
    nlinarith
  have hL0 : 0 < (1 - a' - b') * Real.log x := mul_pos hc hlx
  have hnum : 0 ≤ (1 + η) * (2 * (x : ℝ) / ((p₁ * p₂ : ℕ) : ℝ)) := by positivity
  unfold fiberPrimes
  calc _ ≤ _ := hfib
    _ ≤ (1 + η) * (2 * (x : ℝ) / ((p₁ * p₂ : ℕ) : ℝ)) / ((1 - a' - b') * Real.log x) :=
        div_le_div_of_nonneg_left hnum hL0 hlog
    _ = _ := by push_cast; field_simp

/-! ### The Mertens sums over the pieces -/

/-- Eventually, on every one of finitely many pieces, `Σ 1/p ⩽ c(i+1)/c(i) − 1 + η`. -/
theorem sum_piece_le (c : ℕ → ℝ) (n : ℕ) (hc : ∀ i ∈ range n, 0 < c i ∧ c i ≤ c (i + 1))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, ∀ i ∈ range n, ∑ p ∈ piece c x i, (1 : ℝ) / p ≤ c (i + 1) / c i - 1 + η := by
  rw [Filter.eventually_all_finset]
  intro i hi
  obtain ⟨h0, h1⟩ := hc i hi
  filter_upwards [sum_primesRange_inv_pred_bounds h0 h1 hη] with x hx
  refine le_trans ?_ (hx.2.trans ?_)
  · refine Finset.sum_le_sum fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesRange.mp hp).1.two_le
    apply one_div_le_one_div_of_le (by linarith) (by linarith)
  · have := Real.log_le_sub_one_of_pos (div_pos (h0.trans_le h1) h0)
    linarith

/-! ### The grid theorem -/

/-- The upper Riemann sum of a grid:
`Σᵢ Σₖ (aᵢ₊₁/aᵢ − 1)(bₖ₊₁/bₖ − 1)/(1 − aᵢ₊₁ − bₖ₊₁)`. -/
noncomputable def gridSum (a b : ℕ → ℝ) (n : ℕ) (K : ℕ → ℕ) : ℝ :=
  ∑ i ∈ range n, ∑ k ∈ range (K i),
    (a (i + 1) / a i - 1) * (b (k + 1) / b k - 1) / (1 - a (i + 1) - b (k + 1))

/-- **The grid theorem**: a grid of pieces covering the pairs `(p₁, p₂)` of `T_j`, with
`aᵢ₊₁ + bₖ₊₁ ⩽ 7/10` on every box, gives `W_j ⩽ (gridSum + η)·2x/log x` eventually. -/
theorem switchedW_le_grid (hSW : siegelWalfisz_obligation) (j : Fin 2) (a b : ℕ → ℝ) (n : ℕ)
    (K : ℕ → ℕ) (Kmax : ℕ)
    (ha : ∀ i ∈ range n, 0 < a i ∧ a i ≤ a (i + 1))
    (hb : ∀ k ∈ range Kmax, 0 < b k ∧ b k ≤ b (k + 1))
    (hK : ∀ i ∈ range n, K i ≤ Kmax)
    (hab : ∀ i ∈ range n, ∀ k ∈ range (K i), a (i + 1) + b (k + 1) ≤ 7 / 10)
    (hcov : ∀ᶠ x : ℕ in atTop, ∀ t ∈ tripleSet j x, ∃ i ∈ range n, ∃ k ∈ range (K i),
      t.1 ∈ piece a x i ∧ t.2.1 ∈ piece b x k)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, (switchedW j x : ℝ) ≤ (gridSum a b n K + η) * (2 * x / Real.log x) := by
  set u : ℕ → ℝ := fun i => a (i + 1) / a i - 1 with hu
  set v : ℕ → ℝ := fun k => b (k + 1) / b k - 1 with hv
  set c : ℕ → ℕ → ℝ := fun i k => 1 - a (i + 1) - b (k + 1) with hcdef
  have hu0 : ∀ i ∈ range n, 0 ≤ u i := fun i hi => by
    obtain ⟨h0, h1⟩ := ha i hi
    simp only [hu]; rw [sub_nonneg, le_div_iff₀ h0]; linarith
  have hKk : ∀ i ∈ range n, ∀ k ∈ range (K i), k ∈ range Kmax := fun i hi k hk =>
    Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le (hK i hi))
  have hv0 : ∀ i ∈ range n, ∀ k ∈ range (K i), 0 ≤ v k := fun i hi k hk => by
    obtain ⟨h0, h1⟩ := hb k (hKk i hi k hk)
    simp only [hv]; rw [sub_nonneg, le_div_iff₀ h0]; linarith
  have ha1 : ∀ i ∈ range n, 0 ≤ a (i + 1) := fun i hi => ((ha i hi).1.trans_le (ha i hi).2).le
  have hb1 : ∀ i ∈ range n, ∀ k ∈ range (K i), 0 ≤ b (k + 1) := fun i hi k hk =>
    ((hb k (hKk i hi k hk)).1.trans_le (hb k (hKk i hi k hk)).2).le
  have hc0 : ∀ i ∈ range n, ∀ k ∈ range (K i), 3 / 10 ≤ c i k := fun i hi k hk => by
    have := hab i hi k hk; simp only [hcdef]; linarith
  set S := gridSum a b n K with hS
  set E : ℝ := ∑ i ∈ range n, ∑ k ∈ range (K i), (u i + v k + 1) / c i k with hE
  have hS0 : 0 ≤ S := by
    refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun k hk => ?_
    have := hc0 i hi k hk
    exact div_nonneg (mul_nonneg (hu0 i hi) (hv0 i hi k hk)) (by simp only [hcdef] at this; linarith)
  have hE0 : 0 ≤ E := by
    refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun k hk => ?_
    have := hc0 i hi k hk
    exact div_nonneg (by linarith [hu0 i hi, hv0 i hi k hk]) (by linarith)
  set ε : ℝ := min 1 (η / (S + 2 * E + 1)) with hεdef
  have hε0 : 0 < ε := lt_min one_pos (div_pos hη (by linarith))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεη : ε * (S + 2 * E) ≤ η := by
    have h1 : ε ≤ η / (S + 2 * E + 1) := min_le_right _ _
    have h2 : ε * (S + 2 * E + 1) ≤ η := by
      rw [le_div_iff₀ (by linarith)] at h1; exact h1
    nlinarith
  filter_upwards [fiber_le_box hSW hε0, sum_piece_le a n ha hε0, sum_piece_le b Kmax hb hε0,
    hcov, eventually_ge_atTop 2] with x hbox hsa hsb hcx hx2
  have hx1 : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
  have hlx : 0 < Real.log x := Real.log_pos hx1
  set M : ℝ := (1 + ε) * (2 * x / Real.log x) with hM
  have hM0 : 0 ≤ M := by positivity
  refine (switchedW_le_boxes j x a b n K hcx).trans ?_
  calc ∑ i ∈ range n, ∑ k ∈ range (K i), ∑ p₁ ∈ piece a x i, ∑ p₂ ∈ piece b x k,
        ((fiberPrimes x (p₁ * p₂)).card : ℝ)
      ≤ ∑ i ∈ range n, ∑ k ∈ range (K i), M / c i k *
          ((∑ p₁ ∈ piece a x i, (1 : ℝ) / p₁) * ∑ p₂ ∈ piece b x k, (1 : ℝ) / p₂) := by
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun k hk => ?_
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun p₁ hp₁ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p₂ hp₂ => ?_
        obtain ⟨hp1, -, hp1b⟩ := mem_primesRange.mp hp₁
        obtain ⟨hp2, -, hp2b⟩ := mem_primesRange.mp hp₂
        have := hbox (a (i + 1)) (b (k + 1)) (ha1 i hi) (hb1 i hi k hk) (hab i hi k hk) p₁ p₂
          hp1 hp2 hp1b hp2b
        refine this.trans_eq ?_
        simp only [hM, hcdef]
        have hp10 : (0 : ℝ) < p₁ := by exact_mod_cast hp1.pos
        have hp20 : (0 : ℝ) < p₂ := by exact_mod_cast hp2.pos
        have hc' : 1 - a (i + 1) - b (k + 1) ≠ 0 := by
          have := hc0 i hi k hk; simp only [hcdef] at this; linarith
        field_simp
    _ ≤ ∑ i ∈ range n, ∑ k ∈ range (K i), M / c i k * ((u i + ε) * (v k + ε)) := by
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun k hk => ?_
        have hc' := hc0 i hi k hk
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hM0 (by linarith))
        have h1 := hsa i hi
        have h2 := hsb k (hKk i hi k hk)
        have h10 : 0 ≤ ∑ p₁ ∈ piece a x i, (1 : ℝ) / p₁ :=
          Finset.sum_nonneg fun p _ => by positivity
        exact mul_le_mul h1 h2 (Finset.sum_nonneg fun p _ => by positivity)
          (by linarith [hu0 i hi])
    _ ≤ ∑ i ∈ range n, ∑ k ∈ range (K i), M * ((u i * v k) / c i k + ε * ((u i + v k + 1) / c i k)) := by
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun k hk => ?_
        have hc' := hc0 i hi k hk
        have hcpos : 0 < c i k := by linarith
        have e1 : M / c i k * ((u i + ε) * (v k + ε)) =
            M * (u i * v k / c i k + ε * ((u i + v k + ε) / c i k)) := by
          field_simp; ring
        rw [e1]
        refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) hM0
        refine mul_le_mul_of_nonneg_left ?_ hε0.le
        exact div_le_div_of_nonneg_right (by linarith) hcpos.le
    _ = M * (S + ε * E) := by
        have hSE : S + ε * E = ∑ i ∈ range n, ∑ k ∈ range (K i),
            (u i * v k / c i k + ε * ((u i + v k + 1) / c i k)) := by
          rw [hS, hE, gridSum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        rw [hSE, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
    _ ≤ (S + η) * (2 * x / Real.log x) := by
        have h2x : 0 ≤ 2 * (x : ℝ) / Real.log x := by positivity
        have h1 : (1 + ε) * (S + ε * E) = S + ε * S + ε * E + ε * (ε * E) := by ring
        have h2 : ε * (ε * E) ≤ ε * E := by
          have := mul_nonneg hε0.le hE0
          nlinarith
        have h3 : (1 + ε) * (S + ε * E) ≤ S + η := by
          rw [h1]; nlinarith
        have h4 : M * (S + ε * E) = ((1 + ε) * (S + ε * E)) * (2 * x / Real.log x) := by
          simp only [hM]; ring
        rw [h4]
        exact mul_le_mul_of_nonneg_right h3 h2x

/-! ### The two grids -/

/-- `4x + 3 < x^{201/200}` eventually. -/
theorem eventually_four_mul_add_three_lt :
    ∀ᶠ x : ℕ in atTop, 4 * (x : ℝ) + 3 < (x : ℝ) ^ ((201 : ℝ) / 200) := by
  have hpow : Tendsto (fun x : ℕ => (x : ℝ) ^ ((1 : ℝ) / 200)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hpow.eventually_ge_atTop 8, eventually_ge_atTop 1] with x hx hx1
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx1
  have hx1' : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  have : (x : ℝ) ^ ((201 : ℝ) / 200) = x * x ^ ((1 : ℝ) / 200) := by
    rw [show (201 : ℝ) / 200 = 1 + 1 / 200 by norm_num, Real.rpow_add hx0, Real.rpow_one]
  rw [this]
  nlinarith

/-- From `p₁ ⩾ x^α`, `p₂ ⩾ x^β`, `α + 2β ⩾ 201/200` and `4x + 3 < x^{201/200}`:
`p₁p₂² > 4x + 3`. -/
theorem four_mul_add_three_lt_of {x p₁ p₂ : ℕ} {α β : ℝ} (hx : 1 ≤ x)
    (h4 : 4 * (x : ℝ) + 3 < (x : ℝ) ^ ((201 : ℝ) / 200))
    (h1 : (x : ℝ) ^ α ≤ p₁) (h2 : (x : ℝ) ^ β ≤ p₂) (hαβ : 201 / 200 ≤ α + 2 * β) :
    4 * (x : ℝ) + 3 < (p₁ : ℝ) * p₂ ^ 2 := by
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hsq : ((x : ℝ) ^ β) ^ 2 ≤ (p₂ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have hpow : (x : ℝ) ^ ((201 : ℝ) / 200) ≤ (x : ℝ) ^ α * ((x : ℝ) ^ β) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  calc 4 * (x : ℝ) + 3 < _ := h4
    _ ≤ _ := hpow
    _ ≤ (p₁ : ℝ) * p₂ ^ 2 := mul_le_mul h1 hsq (by positivity) (by positivity)

/-- The grid for `T₁`: columns `aᵢ = (20 + i)/200`, `i < 47`. -/
noncomputable def grid0a (i : ℕ) : ℝ := (20 + (i : ℝ)) / 200

/-- Rows `bₖ = (66 + k)/200`, shared by both grids. -/
noncomputable def grid0b (k : ℕ) : ℝ := (66 + (k : ℝ)) / 200

/-- Column `i` of the `T₁` grid has `(50 − i)/2` rows, reaching `(1 − aᵢ)/2 + 1/400`. -/
def grid0K (i : ℕ) : ℕ := (50 - i) / 2

/-- The column sums of the `T₁` grid. -/
noncomputable def grid0Col (i : ℕ) : ℝ := ∑ k ∈ range ((50 - i) / 2),
    (grid0a (i + 1) / grid0a i - 1) * (grid0b (k + 1) / grid0b k - 1) /
      (1 - grid0a (i + 1) - grid0b (k + 1))

theorem grid0_col_0 : grid0Col 0 ≤ 807033 / 25000000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem grid0_col_1 : grid0Col 1 ≤ 1491977 / 50000000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem grid0_col_2 : grid0Col 2 ≤ 143867 / 5000000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem grid0_col_3 : grid0Col 3 ≤ 1333481 / 50000000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem grid0_col_4 : grid0Col 4 ≤ 2582279 / 100000000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem grid0_col_5 : grid0Col 5 ≤ 2397951 / 100000000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem grid0_col_6 : grid0Col 6 ≤ 465989 / 20000000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem grid0_col_7 : grid0Col 7 ≤ 433223 / 20000000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem grid0_col_8 : grid0Col 8 ≤ 527761 / 25000000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem grid0_col_9 : grid0Col 9 ≤ 1963621 / 100000000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem grid0_col_10 : grid0Col 10 ≤ 1918749 / 100000000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem grid0_col_11 : grid0Col 11 ≤ 223081 / 12500000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem grid0_col_12 : grid0Col 12 ≤ 174793 / 10000000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem grid0_col_13 : grid0Col 13 ≤ 1624777 / 100000000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem grid0_col_14 : grid0Col 14 ≤ 49833 / 3125000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem grid0_col_15 : grid0Col 15 ≤ 370147 / 25000000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem grid0_col_16 : grid0Col 16 ≤ 1455859 / 100000000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem grid0_col_17 : grid0Col 17 ≤ 1349393 / 100000000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem grid0_col_18 : grid0Col 18 ≤ 332277 / 25000000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem grid0_col_19 : grid0Col 19 ≤ 1229043 / 100000000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem grid0_col_20 : grid0Col 20 ≤ 242489 / 20000000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem grid0_col_21 : grid0Col 21 ≤ 1117797 / 100000000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem grid0_col_22 : grid0Col 22 ≤ 1104277 / 100000000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem grid0_col_23 : grid0Col 23 ≤ 1014229 / 100000000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem grid0_col_24 : grid0Col 24 ≤ 1003287 / 100000000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem grid0_col_25 : grid0Col 25 ≤ 28661 / 3125000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem grid0_col_26 : grid0Col 26 ≤ 908377 / 100000000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem grid0_col_27 : grid0Col 27 ≤ 82557 / 10000000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem grid0_col_28 : grid0Col 28 ≤ 409309 / 50000000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem grid0_col_29 : grid0Col 29 ≤ 369319 / 50000000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem grid0_col_30 : grid0Col 30 ≤ 733217 / 100000000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem grid0_col_31 : grid0Col 31 ≤ 655627 / 100000000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem grid0_col_32 : grid0Col 32 ≤ 20359 / 3125000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem grid0_col_33 : grid0Col 33 ≤ 115181 / 20000000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem grid0_col_34 : grid0Col 34 ≤ 286417 / 50000000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem grid0_col_35 : grid0Col 35 ≤ 124729 / 25000000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem grid0_col_36 : grid0Col 36 ≤ 124181 / 25000000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem grid0_col_37 : grid0Col 37 ≤ 84833 / 20000000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem grid0_col_38 : grid0Col 38 ≤ 84537 / 20000000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem grid0_col_39 : grid0Col 39 ≤ 175603 / 50000000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem grid0_col_40 : grid0Col 40 ≤ 21893 / 6250000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem grid0_col_41 : grid0Col 41 ≤ 279633 / 100000000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem grid0_col_42 : grid0Col 42 ≤ 13957 / 5000000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem grid0_col_43 : grid0Col 43 ≤ 20907 / 10000000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem grid0_col_44 : grid0Col 44 ≤ 1671 / 800000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem grid0_col_45 : grid0Col 45 ≤ 27833 / 20000000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem grid0_col_46 : grid0Col 46 ≤ 139149 / 100000000 := by
  simp only [grid0Col, grid0a, grid0b]
  norm_num [Finset.sum_range_succ]

/-- **The `T₁` grid sum**: `S₀ = 0.574705… ⩽ 23/40`. -/
theorem gridSum0_le : gridSum grid0a grid0b 47 grid0K ≤ 23 / 40 := by
  have h : gridSum grid0a grid0b 47 grid0K = ∑ i ∈ range 47, grid0Col i := rfl
  rw [h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  linarith [grid0_col_0, grid0_col_1, grid0_col_2, grid0_col_3, grid0_col_4, grid0_col_5,
    grid0_col_6, grid0_col_7, grid0_col_8, grid0_col_9, grid0_col_10, grid0_col_11,
    grid0_col_12, grid0_col_13, grid0_col_14, grid0_col_15, grid0_col_16, grid0_col_17,
    grid0_col_18, grid0_col_19, grid0_col_20, grid0_col_21, grid0_col_22, grid0_col_23,
    grid0_col_24, grid0_col_25, grid0_col_26, grid0_col_27, grid0_col_28, grid0_col_29,
    grid0_col_30, grid0_col_31, grid0_col_32, grid0_col_33, grid0_col_34, grid0_col_35,
    grid0_col_36, grid0_col_37, grid0_col_38, grid0_col_39, grid0_col_40, grid0_col_41,
    grid0_col_42, grid0_col_43, grid0_col_44, grid0_col_45, grid0_col_46]

/-- The grid for `T₂`: one column `[66/200, 67/200)`. -/
noncomputable def grid1a (i : ℕ) : ℝ := (66 + (i : ℝ)) / 200

/-- **The `T₂` grid sum**: `S₁ = 0.001391… ⩽ 7/5000`. -/
theorem gridSum1_le : gridSum grid1a grid0b 1 (fun _ => 2) ≤ 7 / 5000 := by
  simp only [gridSum, grid1a, grid0b]
  norm_num [Finset.sum_range_succ]

theorem rpow_le_of_le_exp {x : ℕ} (hx : 1 ≤ x) {α β : ℝ} (h : α ≤ β) :
    (x : ℝ) ^ α ≤ (x : ℝ) ^ β :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx) h

/-- **The `T₁` cover**: eventually every triple of `T₁` has `p₁` in a column `i < 47` and `p₂`
in a row `k < (50 − i)/2`. -/
theorem cover0 : ∀ᶠ x : ℕ in atTop, ∀ t ∈ tripleSet 0 x, ∃ i ∈ range 47, ∃ k ∈ range (grid0K i),
    t.1 ∈ piece grid0a x i ∧ t.2.1 ∈ piece grid0b x k := by
  filter_upwards [eventually_four_mul_add_three_lt, eventually_ge_atTop 1] with x h4 hx1
  rintro ⟨p₁, p₂, p₃⟩ ht
  obtain ⟨m, -, htm⟩ := Finset.mem_biUnion.mp ht
  obtain ⟨hp1, hp2, -, -, hz1, hy1, hy2, hN, -⟩ := mem_switchedTriples_zero.mp htm
  rw [le_zN_iff] at hz1
  rw [lt_yN_iff] at hy1
  rw [le_yN_iff] at hy2
  have hN' : (p₁ : ℝ) * p₂ ^ 2 ≤ 4 * x + 3 := by
    have : ((p₁ * p₂ ^ 2 : ℕ) : ℝ) ≤ ((NS x : ℕ) : ℝ) := by exact_mod_cast hN
    push_cast [NS] at this; exact this
  obtain ⟨i, hi, hpi⟩ := exists_mem_piece grid0a hp1 47
    (by convert hz1 using 2; norm_num [grid0a])
    (hy1.trans_le (rpow_le_of_le_exp hx1 (by norm_num [grid0a])))
  have hi47 := Finset.mem_range.mp hi
  have hai := (mem_primesRange.mp hpi).2.1
  obtain ⟨k, hk, hpk⟩ := exists_mem_piece grid0b hp2 (grid0K i)
    ((rpow_le_of_le_exp hx1 (by norm_num [grid0b])).trans hy2)
    (by
      by_contra hcon
      rw [not_lt] at hcon
      have hKi : (49 : ℝ) ≤ 2 * (grid0K i : ℝ) + i := by
        have : 49 ≤ 2 * grid0K i + i := by unfold grid0K; omega
        exact_mod_cast this
      have := four_mul_add_three_lt_of hx1 h4 hai hcon
        (by simp only [grid0a, grid0b]; linarith)
      linarith)
  exact ⟨i, hi, k, hk, hpi, hpk⟩

/-- **The `T₂` cover**: eventually every triple of `T₂` has `p₁ ∈ [x^{66/200}, x^{67/200})` and
`p₂` in one of the rows `[x^{66/200}, x^{67/200})`, `[x^{67/200}, x^{68/200})`. -/
theorem cover1 : ∀ᶠ x : ℕ in atTop, ∀ t ∈ tripleSet 1 x, ∃ i ∈ range 1, ∃ k ∈ range 2,
    t.1 ∈ piece grid1a x i ∧ t.2.1 ∈ piece grid0b x k := by
  filter_upwards [eventually_four_mul_add_three_lt, eventually_ge_atTop 1] with x h4 hx1
  rintro ⟨p₁, p₂, p₃⟩ ht
  obtain ⟨m, -, htm⟩ := Finset.mem_biUnion.mp ht
  obtain ⟨hp1, hp2, -, -, hy1, h12, hN, -⟩ := mem_switchedTriples_one.mp htm
  rw [le_yN_iff] at hy1
  have hN' : (p₁ : ℝ) * p₂ ^ 2 ≤ 4 * x + 3 := by
    have : ((p₁ * p₂ ^ 2 : ℕ) : ℝ) ≤ ((NS x : ℕ) : ℝ) := by exact_mod_cast hN
    push_cast [NS] at this; exact this
  have h12' : (p₁ : ℝ) ≤ p₂ := by exact_mod_cast h12
  have hlow : (x : ℝ) ^ ((66 : ℝ) / 200) ≤ p₁ :=
    (rpow_le_of_le_exp hx1 (by norm_num)).trans hy1
  have hp1up : (p₁ : ℝ) < (x : ℝ) ^ ((67 : ℝ) / 200) := by
    by_contra hcon
    rw [not_lt] at hcon
    have := four_mul_add_three_lt_of hx1 h4 hcon (hcon.trans h12') (by norm_num)
    linarith
  have hp2up : (p₂ : ℝ) < (x : ℝ) ^ ((68 : ℝ) / 200) := by
    by_contra hcon
    rw [not_lt] at hcon
    have := four_mul_add_three_lt_of hx1 h4 hlow hcon (by norm_num)
    linarith
  refine ⟨0, Finset.mem_range.mpr one_pos, ?_⟩
  obtain ⟨k, hk, hpk⟩ := exists_mem_piece grid0b hp2 2
    (by simpa [grid0b] using hlow.trans h12') (by convert hp2up using 2; norm_num [grid0b])
  refine ⟨k, hk, mem_primesRange.mpr ⟨hp1, by convert hlow using 2; norm_num [grid1a], ?_⟩, hpk⟩
  convert hp1up using 2; norm_num [grid1a]

/-! ### The density bound -/

/-- The explicit densities: `D₀ = 23/40` for `T₁` and `D₁ = 7/5000` for `T₂`. -/
noncomputable def switchedDensityBound (j : Fin 2) : ℝ := if j = 0 then 23 / 40 else 7 / 5000

theorem switchedMass_le_zero (hSW : siegelWalfisz_obligation) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, (switchedW 0 x : ℝ) ≤ (switchedDensityBound 0 + η) * (2 * x / Real.log x) := by
  have h := switchedW_le_grid hSW 0 grid0a grid0b 47 grid0K 25
    (fun i _ => ⟨by unfold grid0a; positivity, by unfold grid0a; push_cast; linarith⟩)
    (fun k _ => ⟨by unfold grid0b; positivity, by unfold grid0b; push_cast; linarith⟩)
    (fun i _ => by unfold grid0K; omega)
    (fun i hi k hk => by
      have hi' := Finset.mem_range.mp hi
      have hk' := Finset.mem_range.mp hk
      have : i + k ≤ 52 := by unfold grid0K at hk'; omega
      have : (i : ℝ) + k ≤ 52 := by exact_mod_cast this
      simp only [grid0a, grid0b]; push_cast; linarith)
    cover0 hη
  filter_upwards [h, eventually_ge_atTop 2] with x hx hx2
  have hx1 : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
  have h2x : 0 ≤ 2 * (x : ℝ) / Real.log x := div_nonneg (by positivity) (Real.log_pos hx1).le
  refine hx.trans (mul_le_mul_of_nonneg_right ?_ h2x)
  have e : switchedDensityBound 0 = 23 / 40 := by simp [switchedDensityBound]
  rw [e]
  linarith [gridSum0_le]

theorem switchedMass_le_one (hSW : siegelWalfisz_obligation) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, (switchedW 1 x : ℝ) ≤ (switchedDensityBound 1 + η) * (2 * x / Real.log x) := by
  have h := switchedW_le_grid hSW 1 grid1a grid0b 1 (fun _ => 2) 2
    (fun i _ => ⟨by unfold grid1a; positivity, by unfold grid1a; push_cast; linarith⟩)
    (fun k _ => ⟨by unfold grid0b; positivity, by unfold grid0b; push_cast; linarith⟩)
    (fun i _ => le_rfl)
    (fun i hi k hk => by
      have hi' := Finset.mem_range.mp hi
      have hk' := Finset.mem_range.mp hk
      interval_cases i; interval_cases k <;> norm_num [grid1a, grid0b])
    cover1 hη
  filter_upwards [h, eventually_ge_atTop 2] with x hx hx2
  have hx1 : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
  have h2x : 0 ≤ 2 * (x : ℝ) / Real.log x := div_nonneg (by positivity) (Real.log_pos hx1).le
  refine hx.trans (mul_le_mul_of_nonneg_right ?_ h2x)
  have e : switchedDensityBound 1 = 7 / 5000 := by simp [switchedDensityBound]
  rw [e]
  linarith [gridSum1_le]

/-- **The density (6.3), upper bound** (WS2), conditional on `siegelWalfisz_obligation`:
for `j = 0, 1` and every `η > 0`, eventually `W_j(x) ⩽ (D_j + η)·2x/log x`, with `D₀ = 23/40`
(an upper Riemann sum for `δ(B₁) = chenDelta1 (1/1000) ≈ 0.499`) and `D₁ = 7/5000` (for
`δ(B₂) = chenDelta2 (1/1000) ≈ 4·10⁻⁵`). -/
theorem switchedMass_le (hSW : siegelWalfisz_obligation) (j : Fin 2) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, (switchedW j x : ℝ) ≤ (switchedDensityBound j + η) * (2 * x / Real.log x) := by
  fin_cases j
  · exact switchedMass_le_zero hSW hη
  · exact switchedMass_le_one hSW hη

/-! ### A lower bound `W_j ≫ x/log x` (for the size transfer of WS3) -/

/-- `θ(B) − θ(A) ⩽ #{A < p ⩽ B}·log B`. -/
theorem theta_sub_le_card_mul_log (A B : ℕ) (hAB : A ≤ B) :
    Chebyshev.theta B - Chebyshev.theta A ≤ (((Ioc A B).filter Nat.Prime).card : ℝ) * Real.log B := by
  rw [theta_sub_theta A B hAB, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun p hp => ?_
  obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
  have := (Finset.mem_Ioc.mp hp1)
  exact Real.log_le_log (by exact_mod_cast hp2.pos) (by exact_mod_cast this.2)

/-- **The fibre count, lower bound**: eventually, for every `1 ⩽ q ⩽ x^{7/10}`, the fibre
has at least `(x/q)/(2 log x)` primes. -/
theorem fiberCount_ge (hSW : siegelWalfisz_obligation) :
    ∀ᶠ x : ℕ in atTop, ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (x : ℝ) ^ ((7 : ℝ) / 10) →
      (x : ℝ) / q / (2 * Real.log x) ≤ ((fiberPrimes x q).card : ℝ) := by
  obtain ⟨C₀, hC₀⟩ := MoebiusPNT.theta_nat_bound hSW 1 one_pos
  set C := |C₀| with hCdef
  have hC : ∀ N : ℕ, 2 ≤ N → |Chebyshev.theta N - N| ≤ C * N / Real.log N := by
    intro N hN
    have h := hC₀ N hN
    rw [Real.rpow_one] at h
    refine h.trans (div_le_div_of_nonneg_right ?_ (Real.log_natCast_nonneg N))
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg N)
  have hpow : Tendsto (fun x : ℕ => (x : ℝ) ^ ((3 : ℝ) / 10)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hpow.eventually_ge_atTop 4, hlog.eventually_ge_atTop (80 * C + 2 * Real.log 6 + 1),
    eventually_ge_atTop 2] with x hxp hxl hx2 q hq hqx
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hxq := rpow_le_div_of_le hx0 hq0 hqx
  have hC0 : 0 ≤ C := abs_nonneg _
  set A := (2 * x + 2) / q with hAdef
  set B := (4 * x + 2) / q with hBdef
  have hAr : (2 * (x : ℝ) + 2) / q - 1 ≤ A := by
    have h := Nat.lt_div_mul_add (a := 2 * x + 2) (b := q) hq
    have h' : ((2 * x + 2 : ℕ) : ℝ) < (((2 * x + 2) / q * q + q : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    rw [div_sub_one hq0.ne', div_le_iff₀ hq0]
    linarith
  have hAle : (A : ℝ) ≤ (2 * (x : ℝ) + 2) / q := by
    have := Nat.cast_div_le (m := 2 * x + 2) (n := q) (α := ℝ); push_cast at this; exact this
  have hBr : (4 * (x : ℝ) + 2) / q - 1 ≤ B := by
    have h := Nat.lt_div_mul_add (a := 4 * x + 2) (b := q) hq
    have h' : ((4 * x + 2 : ℕ) : ℝ) < (((4 * x + 2) / q * q + q : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    rw [div_sub_one hq0.ne', div_le_iff₀ hq0]
    linarith
  have hBle : (B : ℝ) ≤ (4 * (x : ℝ) + 2) / q := by
    have := Nat.cast_div_le (m := 4 * x + 2) (n := q) (α := ℝ); push_cast at this; exact this
  have hxq4 : (4 : ℝ) ≤ x / q := hxp.trans hxq
  have hAx : (x : ℝ) / q ≤ A := by
    have : (x : ℝ) / q ≤ (2 * (x : ℝ) + 2) / q - 1 := by
      have e : (2 * (x : ℝ) + 2) / q = 2 * (x / q) + 2 / q := by ring
      have : 0 ≤ 2 / (q : ℝ) := by positivity
      linarith
    linarith
  have hA2 : 2 ≤ A := by have : (2 : ℝ) ≤ A := by linarith
                         exact_mod_cast this
  have hAB : A ≤ B := Nat.div_le_div_right (by omega)
  have hB2 : 2 ≤ B := hA2.trans hAB
  have hB6 : (B : ℝ) ≤ 6 * (x / q) := by
    refine hBle.trans ?_
    have e : (4 * (x : ℝ) + 2) / q = 4 * (x / q) + 2 / q := by ring
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have : 2 / (q : ℝ) ≤ 2 := by rw [div_le_iff₀ hq0]; nlinarith
    linarith
  have hBA : 2 * ((x : ℝ) / q) - 1 ≤ (B : ℝ) - A := by
    have e1 : (4 * (x : ℝ) + 2) / q - 1 - (2 * (x : ℝ) + 2) / q = 2 * (x / q) - 1 := by ring
    linarith
  -- logarithms
  have hlx : 0 < Real.log x := by have := Real.log_nonneg (show (1:ℝ) ≤ 6 by norm_num); linarith
  have hlA : (3 / 10) * Real.log x ≤ Real.log A := by
    have h := Real.log_le_log (by positivity) (hxq.trans hAx)
    rwa [Real.log_rpow hx0] at h
  have hlA0 : 0 < Real.log A := by nlinarith
  have hlB : Real.log B ≤ 2 * Real.log x := by
    have h1 : Real.log B ≤ Real.log (6 * x) := by
      refine Real.log_le_log (by positivity) (hB6.trans ?_)
      have : (x : ℝ) / q ≤ x := div_le_self hx0.le (by exact_mod_cast hq)
      linarith
    rw [Real.log_mul (by norm_num) hx0.ne'] at h1
    linarith
  have hlB0 : 0 < Real.log B := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
  have hlAB : Real.log A ≤ Real.log B := Real.log_le_log (by positivity) (by exact_mod_cast hAB)
  -- θ(B) − θ(A) ⩾ x/q
  have hθ : (x : ℝ) / q ≤ Chebyshev.theta B - Chebyshev.theta A := by
    have h1 := hC B hB2
    have h2 := hC A hA2
    rw [abs_le] at h1 h2
    have e1 : C * B / Real.log B ≤ C * B / Real.log A :=
      div_le_div_of_nonneg_left (by positivity) hlA0 hlAB
    have e2 : C * A / Real.log A ≤ C * B / Real.log A :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hAB) hC0) hlA0.le
    have e3 : 2 * (C * B / Real.log A) ≤ (x : ℝ) / q - 1 := by
      have hxq0 : (0 : ℝ) ≤ x / q := by positivity
      have hk : 80 * C ≤ Real.log x := by
        have := Real.log_nonneg (show (1:ℝ) ≤ 6 by norm_num); linarith
      have hLA24 : 24 * C ≤ Real.log A := by nlinarith
      have h34 : 3 / 4 * ((x : ℝ) / q) ≤ x / q - 1 := by linarith
      rw [← mul_div_assoc, div_le_iff₀ hlA0]
      calc 2 * (C * B) ≤ 12 * C * (x / q) := by nlinarith
        _ ≤ (3 / 4 * ((x : ℝ) / q)) * (24 * C) := by nlinarith
        _ ≤ ((x : ℝ) / q - 1) * Real.log A :=
            mul_le_mul h34 hLA24 (by positivity) (by linarith)
    linarith
  have hcard := theta_sub_le_card_mul_log A B hAB
  have hfin : (x : ℝ) / q / (2 * Real.log x) ≤ (((Ioc A B).filter Nat.Prime).card : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hc0 : (0 : ℝ) ≤ (((Ioc A B).filter Nat.Prime).card : ℝ) := Nat.cast_nonneg _
    nlinarith
  exact hfin

/-- On every piece, `Σ 1/p ⩾ (log(c(i+1)/c(i)) − η)/2`, eventually. -/
theorem sum_piece_ge (c : ℕ → ℝ) (i : ℕ) (h0 : 0 < c i) (h1 : c i ≤ c (i + 1)) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, (Real.log (c (i + 1) / c i) - η) / 2 ≤ ∑ p ∈ piece c x i, (1 : ℝ) / p := by
  filter_upwards [sum_primesRange_inv_pred_bounds h0 h1 hη] with x hx
  unfold piece
  calc (Real.log (c (i + 1) / c i) - η) / 2
      ≤ 1 / 2 * ∑ q ∈ primesRange ((x : ℝ) ^ c i) ((x : ℝ) ^ c (i + 1)), 1 / ((q : ℝ) - 1) := by
        linarith [hx.1]
    _ = ∑ q ∈ primesRange ((x : ℝ) ^ c i) ((x : ℝ) ^ c (i + 1)), 1 / 2 * (1 / ((q : ℝ) - 1)) := by
        rw [Finset.mul_sum]
    _ ≤ _ := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesRange.mp hp).1.two_le
        have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        rw [show (1 : ℝ) / 2 * (1 / ((p : ℝ) - 1)) = 1 / (2 * ((p : ℝ) - 1)) by
          field_simp]
        exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- **The box lower bound**: if one box `[x^a, x^{a'}) × [x^b, x^{b'})`, `b' + a' ⩽ 7/10`, lies
in the triples of `T_j` with any `p₃` of the fibre, then `W_j ⩾ c·x/log x` eventually, for some
`c > 0`. -/
theorem switchedW_ge_of_box (hSW : siegelWalfisz_obligation) (j : Fin 2) (a b : ℕ → ℝ)
    (ha0 : 0 < a 0) (ha : a 0 < a 1) (hb0 : 0 < b 0) (hb : b 0 < b 1) (hab : a 1 + b 1 ≤ 7 / 10)
    (hmem : ∀ᶠ x : ℕ in atTop, ∀ p₁ ∈ piece a x 0, ∀ p₂ ∈ piece b x 0,
      ∀ p₃ ∈ fiberPrimes x (p₁ * p₂), (p₁, p₂, p₃) ∈ switchedTriples j x (p₁ * p₂ * p₃)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop, c * x / Real.log x ≤ (switchedW j x : ℝ) := by
  set La := Real.log (a 1 / a 0) with hLa
  set Lb := Real.log (b 1 / b 0) with hLb
  have hLa0 : 0 < La := Real.log_pos (by rw [one_lt_div ha0]; exact ha)
  have hLb0 : 0 < Lb := Real.log_pos (by rw [one_lt_div hb0]; exact hb)
  refine ⟨La * Lb / 32, by positivity, ?_⟩
  filter_upwards [hmem, fiberCount_ge hSW, sum_piece_ge a 0 ha0 ha.le (half_pos hLa0),
    sum_piece_ge b 0 hb0 hb.le (half_pos hLb0), eventually_ge_atTop 2] with x hm hfib hsa hsb hx2
  have hx1 : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
  have hx0 : (0 : ℝ) < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos hx1
  -- the box triples
  set Bx := (piece a x 0 ×ˢ piece b x 0).biUnion
    (fun pr => (fiberPrimes x (pr.1 * pr.2)).image fun p₃ => (pr.1, pr.2, p₃)) with hBx
  have hsub : Bx ⊆ tripleSet j x := by
    intro t ht
    simp only [hBx, Finset.mem_biUnion, Finset.mem_product, Finset.mem_image] at ht
    obtain ⟨⟨p₁, p₂⟩, ⟨h1, h2⟩, p₃, h3, rfl⟩ := ht
    have htm := hm p₁ h1 p₂ h2 p₃ h3
    refine Finset.mem_biUnion.mpr ⟨p₁ * p₂ * p₃, ?_, htm⟩
    have hq : 0 < p₁ * p₂ := Nat.mul_pos (mem_primesRange.mp h1).1.pos (mem_primesRange.mp h2).1.pos
    obtain ⟨⟨hl, hu⟩, -⟩ := Finset.mem_filter.mp h3 |>.imp_left Finset.mem_Ioc.mp
    rw [switchedValues, Finset.mem_Ico]
    rw [Nat.div_lt_iff_lt_mul hq] at hl
    rw [Nat.le_div_iff_mul_le hq] at hu
    constructor <;> nlinarith
  have hcardB : (Bx.card : ℝ) = ∑ p₁ ∈ piece a x 0, ∑ p₂ ∈ piece b x 0,
      ((fiberPrimes x (p₁ * p₂)).card : ℝ) := by
    rw [hBx, Finset.card_biUnion]
    · push_cast
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
      rw [Finset.card_image_of_injective _ (fun u v h => by simpa using h)]
    · intro pr _ pr' _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t ht ht'
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨v, -, hv⟩ := Finset.mem_image.mp ht'
      apply hne
      simp only [Prod.mk.injEq] at hv
      exact Prod.ext hv.1.symm hv.2.1.symm
  -- each fibre
  have hfib' : ∀ p₁ ∈ piece a x 0, ∀ p₂ ∈ piece b x 0,
      (x : ℝ) / (2 * Real.log x) * ((1 / (p₁ : ℝ)) * (1 / p₂)) ≤
        ((fiberPrimes x (p₁ * p₂)).card : ℝ) := by
    intro p₁ h1 p₂ h2
    obtain ⟨hp1, -, hp1b⟩ := mem_primesRange.mp h1
    obtain ⟨hp2, -, hp2b⟩ := mem_primesRange.mp h2
    have hq : 1 ≤ p₁ * p₂ := Nat.mul_pos hp1.pos hp2.pos
    have hqlt : ((p₁ * p₂ : ℕ) : ℝ) < (x : ℝ) ^ (a 1 + b 1) := by
      push_cast; rw [Real.rpow_add hx0]
      exact mul_lt_mul'' hp1b hp2b (by positivity) (by positivity)
    have hqx : ((p₁ * p₂ : ℕ) : ℝ) ≤ (x : ℝ) ^ ((7 : ℝ) / 10) :=
      hqlt.le.trans (Real.rpow_le_rpow_of_exponent_le hx1.le hab)
    refine le_trans (le_of_eq ?_) (hfib (p₁ * p₂) hq hqx)
    push_cast
    have : (0 : ℝ) < p₁ := by exact_mod_cast hp1.pos
    have : (0 : ℝ) < p₂ := by exact_mod_cast hp2.pos
    field_simp
  have hsum : (x : ℝ) / (2 * Real.log x) * ((La / 4) * (Lb / 4)) ≤ (switchedW j x : ℝ) := by
    rw [switchedW_eq_card]
    refine le_trans ?_ (Nat.cast_le.mpr (Finset.card_le_card hsub))
    rw [hcardB]
    have hA : La / 4 ≤ ∑ p₁ ∈ piece a x 0, (1 : ℝ) / p₁ := by linarith [hsa]
    have hB : Lb / 4 ≤ ∑ p₂ ∈ piece b x 0, (1 : ℝ) / p₂ := by linarith [hsb]
    calc (x : ℝ) / (2 * Real.log x) * ((La / 4) * (Lb / 4))
        ≤ (x : ℝ) / (2 * Real.log x) * ((∑ p₁ ∈ piece a x 0, (1 : ℝ) / p₁) *
            ∑ p₂ ∈ piece b x 0, (1 : ℝ) / p₂) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hA hB (by positivity) (by linarith))
            (by positivity)
      _ = ∑ p₁ ∈ piece a x 0, ∑ p₂ ∈ piece b x 0,
            (x : ℝ) / (2 * Real.log x) * ((1 / (p₁ : ℝ)) * (1 / p₂)) := by
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p₁ _ => ?_
          rw [Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum fun p₁ h1 => Finset.sum_le_sum fun p₂ h2 => hfib' p₁ h1 p₂ h2
  refine le_trans (le_of_eq ?_) hsum
  field_simp
  ring

/-- A prime of the fibre over `q ⩽ x^s` is at least `x^{1−s}`. -/
theorem rpow_le_of_mem_fiber {x q p₃ : ℕ} {s : ℝ} (hx : 1 ≤ x) (hq : 1 ≤ q)
    (hp : p₃ ∈ fiberPrimes x q) (hqs : (q : ℝ) ≤ (x : ℝ) ^ s) : (x : ℝ) ^ (1 - s) ≤ p₃ := by
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  obtain ⟨⟨hl, -⟩, -⟩ := (Finset.mem_filter.mp hp).imp_left Finset.mem_Ioc.mp
  rw [Nat.div_lt_iff_lt_mul hq] at hl
  have h1 : (x : ℝ) < (p₃ : ℝ) * q := by
    have : ((2 * x + 2 : ℕ) : ℝ) < ((p₃ * q : ℕ) : ℝ) := by exact_mod_cast hl
    push_cast at this; linarith
  have h2 : (x : ℝ) < (p₃ : ℝ) * (x : ℝ) ^ s :=
    h1.trans_le (mul_le_mul_of_nonneg_left hqs (Nat.cast_nonneg _))
  have hs : (0 : ℝ) < (x : ℝ) ^ s := Real.rpow_pos_of_pos hx0 s
  have e : (x : ℝ) = (x : ℝ) ^ (1 - s) * (x : ℝ) ^ s := by
    rw [← Real.rpow_add hx0]; simp
  have h3 : (x : ℝ) ^ (1 - s) * (x : ℝ) ^ s < (p₃ : ℝ) * (x : ℝ) ^ s := by
    calc (x : ℝ) ^ (1 - s) * (x : ℝ) ^ s = x := e.symm
      _ < _ := h2
  exact (lt_of_mul_lt_mul_right h3 hs.le).le

/-- The product bound on a box: `p₁ < x^α`, `p₂ < x^β` give `p₂²p₁ < x^{2β + α}`. -/
theorem sq_mul_lt_rpow {x p₁ p₂ : ℕ} {α β : ℝ} (hx : 1 ≤ x) (h1 : (p₁ : ℝ) < (x : ℝ) ^ α)
    (h2 : (p₂ : ℝ) < (x : ℝ) ^ β) : (p₂ : ℝ) ^ 2 * p₁ < (x : ℝ) ^ (2 * β + α) := by
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  rw [Real.rpow_add hx0, show 2 * β = β + β by ring, Real.rpow_add hx0, sq]
  have := mul_lt_mul'' h2 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact mul_lt_mul'' this h1 (by positivity) (Nat.cast_nonneg _)

/-- `x^{s} ⩽ 4x + 3` for `s ⩽ 1`. -/
theorem rpow_le_four_mul_add_three {x : ℕ} {s : ℝ} (hx : 1 ≤ x) (hs : s ≤ 1) :
    (x : ℝ) ^ s ≤ 4 * x + 3 := by
  have h1 : (x : ℝ) ^ s ≤ (x : ℝ) ^ (1 : ℝ) := rpow_le_of_le_exp hx hs
  rw [Real.rpow_one] at h1
  have : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  linarith

/-- The pairs of a box have `q = p₁p₂ ⩽ x^{a'+b'}`. -/
theorem prod_le_rpow_of_piece {x p₁ p₂ : ℕ} {a b : ℕ → ℝ} (hx : 1 ≤ x)
    (h1 : p₁ ∈ piece a x 0) (h2 : p₂ ∈ piece b x 0) :
    ((p₁ * p₂ : ℕ) : ℝ) ≤ (x : ℝ) ^ (a 1 + b 1) := by
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  push_cast
  rw [Real.rpow_add hx0]
  exact (mul_lt_mul'' (mem_primesRange.mp h1).2.2 (mem_primesRange.mp h2).2.2
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)).le

/-- The `T₁` box `[x^{1/5}, x^{1/4}) × [x^{17/50}, x^{9/25})`. -/
noncomputable def box0a (i : ℕ) : ℝ := if i = 0 then 1 / 5 else 1 / 4
noncomputable def box0b (i : ℕ) : ℝ := if i = 0 then 17 / 50 else 9 / 25

/-- The `T₂` box `[x^{1995/6000}, x^{1996/6000}) × [x^{1997/6000}, x^{2002/6000})`. -/
noncomputable def box1a (i : ℕ) : ℝ := if i = 0 then 1995 / 6000 else 1996 / 6000
noncomputable def box1b (i : ℕ) : ℝ := if i = 0 then 1997 / 6000 else 2002 / 6000

theorem box_mem_zero : ∀ᶠ x : ℕ in atTop, ∀ p₁ ∈ piece box0a x 0, ∀ p₂ ∈ piece box0b x 0,
    ∀ p₃ ∈ fiberPrimes x (p₁ * p₂), (p₁, p₂, p₃) ∈ switchedTriples 0 x (p₁ * p₂ * p₃) := by
  filter_upwards [eventually_ge_atTop 1] with x hx p₁ h1 p₂ h2 p₃ h3
  obtain ⟨hp1, hl1, hu1⟩ := mem_primesRange.mp h1
  obtain ⟨hp2, hl2, hu2⟩ := mem_primesRange.mp h2
  simp only [box0a, box0b, ite_true] at hl1 hu1 hl2 hu2
  have hq : 1 ≤ p₁ * p₂ := Nat.mul_pos hp1.pos hp2.pos
  have hqs := prod_le_rpow_of_piece hx h1 h2
  simp only [box0a, box0b, one_ne_zero, ite_false] at hqs
  have hp3 := rpow_le_of_mem_fiber hx hq h3 hqs
  rw [mem_switchedTriples_zero_real]
  refine ⟨hp1, hp2, (Finset.mem_filter.mp h3).2, rfl,
    (rpow_le_of_le_exp hx (by norm_num)).trans hl1,
    hu1.trans_le (rpow_le_of_le_exp hx (by norm_num)),
    (rpow_le_of_le_exp hx (by norm_num)).trans hl2, ?_,
    (rpow_le_of_le_exp hx (by norm_num)).trans hp3⟩
  exact (sq_mul_lt_rpow hx hu1 hu2).le.trans (rpow_le_four_mul_add_three hx (by norm_num))

theorem box_mem_one : ∀ᶠ x : ℕ in atTop, ∀ p₁ ∈ piece box1a x 0, ∀ p₂ ∈ piece box1b x 0,
    ∀ p₃ ∈ fiberPrimes x (p₁ * p₂), (p₁, p₂, p₃) ∈ switchedTriples 1 x (p₁ * p₂ * p₃) := by
  filter_upwards [eventually_ge_atTop 1] with x hx p₁ h1 p₂ h2 p₃ h3
  obtain ⟨hp1, hl1, hu1⟩ := mem_primesRange.mp h1
  obtain ⟨hp2, hl2, hu2⟩ := mem_primesRange.mp h2
  simp only [box1a, box1b, ite_true] at hl1 hu1 hl2 hu2
  have hq : 1 ≤ p₁ * p₂ := Nat.mul_pos hp1.pos hp2.pos
  have hqs := prod_le_rpow_of_piece hx h1 h2
  simp only [box1a, box1b, one_ne_zero, ite_false] at hqs
  have hp3 := rpow_le_of_mem_fiber hx hq h3 hqs
  have h12 : (p₁ : ℝ) ≤ p₂ := hu1.le.trans ((rpow_le_of_le_exp hx (by norm_num)).trans hl2)
  rw [mem_switchedTriples_one_real]
  refine ⟨hp1, hp2, (Finset.mem_filter.mp h3).2, rfl,
    (rpow_le_of_le_exp hx (by norm_num)).trans hl1, by exact_mod_cast h12, ?_,
    (rpow_le_of_le_exp hx (by norm_num)).trans hp3⟩
  exact (sq_mul_lt_rpow hx hu1 hu2).le.trans (rpow_le_four_mul_add_three hx (by norm_num))

/-- **The lower bound** `W_j ⩾ c·x/log x` (both `j`), conditional on
`siegelWalfisz_obligation`: one box inside each region, with the fibre count from below. Used
only for the sizes in the linear-sieve hypotheses (WS3). -/
theorem switchedW_ge (hSW : siegelWalfisz_obligation) (j : Fin 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop, c * x / Real.log x ≤ (switchedW j x : ℝ) := by
  fin_cases j
  · exact switchedW_ge_of_box hSW 0 box0a box0b (by norm_num [box0a])
      (by norm_num [box0a]) (by norm_num [box0b]) (by norm_num [box0b])
      (by norm_num [box0a, box0b]) box_mem_zero
  · exact switchedW_ge_of_box hSW 1 box1a box1b (by norm_num [box1a])
      (by norm_num [box1a]) (by norm_num [box1b]) (by norm_num [box1b])
      (by norm_num [box1a, box1b]) box_mem_one

end PsiQ2.SwitchedMass
