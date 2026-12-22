import PsiQ2.SophieGermain.LowerBound.KFrameInterface
import PsiQ2.SophieGermain.LowerBound.CharacterTransfer
import PsiQ2.Analytic.Perron

/-!
# The type-II engine, machine-checked (Brief 61, WS2–WS4)

The formalization of Koukoulopoulos' Theorem 26.6 proof, following the §15.1
extraction (`docs/sg_character_large_sieve.md`) literally — the arrangement is
fixed, not discovered. The honesty frame is unchanged: this is a
general-sequence character-sum inequality, not a distribution estimate;
nothing about primes is proved anywhere in this file.

## The arrangement, per §15.1 steps 1–4 (WS2)

1. **Support reduction** (`truncAt`): since only `n ≤ x` matter, `f` may be
   truncated to `[1, x]` without changing any convolution value in the
   truncated sums; the ℓ² norm can only decrease. Machine-checked as exact
   equalities, not a `wlog` invocation.
2. **Discretization**: for natural `y` and positive natural `a`, the
   indicators `1_{a ≤ y}` and `1_{a ≤ y+1/2}` agree (the integrality gap),
   and `a ≠ y+1/2` always, whence the log-separation
   `|log((y+1/2)/a)| ≥ 1/(4(y+1/2))` — the case-split at `2y` compressed in
   the source's "`≫ 1/y`" is written out in full.
3. **The Perron expansion** at `α = 1/log x`, `T = x²`: the verbatim
   application of `perron_lemma` per pair `(m,n)`, the numerator bound
   `(Y/mn)^α ≤ e²` from `Y ≤ x + 1/2` and `α·log x = 1`, and the separation
   of variables `(Y/mn)^{α+it} = Y^{α+it}·m^{-(α+it)}·n^{-(α+it)}` — real
   exponentials throughout, no complex-power machinery, matching
   `perronIntegrand`'s representation.
4. **The twisted sums** `F_t(χ)`, `G_t(χ)` and their support bookkeeping.
-/

namespace PsiQ2

open Finset Real Complex DirichletCharacter ZMod
open scoped NNReal

noncomputable section

attribute [local instance] Classical.propDecidable

section SupportReduction

/-- **The truncation of a sequence to `[0, x]`** — step 1 of the fixed
arrangement: since only `n ≤ x` matter in the truncated sums, `f` may be
replaced by `f·1_{[1,x]}` without changing anything the theorem sees. -/
def truncAt (x : ℕ) (f : ℕ → ℂ) : ℕ → ℂ := fun m => if m ≤ x then f m else 0

theorem truncAt_of_le (x : ℕ) (f : ℕ → ℂ) {m : ℕ} (hm : m ≤ x) :
    truncAt x f m = f m := if_pos hm

theorem truncAt_of_lt (x : ℕ) (f : ℕ → ℂ) {m : ℕ} (hm : x < m) :
    truncAt x f m = 0 := if_neg (not_le.mpr hm)

/-- The convolution values at `n ≤ x` are unchanged by truncation: every
divisor `m` of `n` and its co-divisor `n/m` are at most `n ≤ x`. -/
theorem dirichletConvC_truncAt_of_le (x : ℕ) (f g : ℕ → ℂ) {n : ℕ} (hn : n ≤ x) :
    dirichletConvC (truncAt x f) (truncAt x g) n = dirichletConvC f g n := by
  unfold dirichletConvC
  apply Finset.sum_congr rfl
  intro m hm
  rcases n with _ | n'
  · simp at hm
  · have hn0 : 0 < n' + 1 := Nat.succ_pos n'
    have hmdvd : m ∣ n' + 1 := (Nat.mem_divisors.mp hm).1
    have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hmdvd hn0
    have hmle : m ≤ n' + 1 := Nat.le_of_dvd hn0 hmdvd
    have hmcmle : (n' + 1) / m ≤ n' + 1 := Nat.div_le_self _ _
    rw [truncAt_of_le x f (hmle.trans hn), truncAt_of_le x g (hmcmle.trans hn)]

/-- The truncated character sums — hence their maxima — are identical for the
truncated and untracked sequences, at every `y ≤ x`. -/
theorem maxTruncatedCharSum_truncAt (q x : ℕ) (f g : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) :
    maxTruncatedCharSum q x (dirichletConvC (truncAt x f) (truncAt x g)) χ =
      maxTruncatedCharSum q x (dirichletConvC f g) χ := by
  unfold maxTruncatedCharSum
  refine Finset.sup'_congr _ rfl fun y hy => ?_
  have hyx : y ≤ x := by
    have h1 := Finset.mem_range.mp hy
    omega
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  have hny : n ≤ y := by
    have h1 := Finset.mem_range.mp hn
    omega
  rw [dirichletConvC_truncAt_of_le x f g (hny.trans hyx)]

/-- The pointwise norm-square of a truncation never exceeds the original. -/
theorem truncAt_norm_sq_le (x : ℕ) (f : ℕ → ℂ) (m : ℕ) :
    ‖truncAt x f m‖ ^ 2 ≤ ‖f m‖ ^ 2 := by
  by_cases hm : m ≤ x
  · rw [truncAt_of_le x f hm]
  · rw [truncAt_of_lt x f (not_le.mp hm)]
    simp

/-- The ℓ² sum of the truncation over any range is at most the original's. -/
theorem sum_norm_sq_truncAt_le (x M : ℕ) (f : ℕ → ℂ) :
    ∑ m ∈ Finset.Icc 1 M, ‖truncAt x f m‖ ^ 2 ≤ ∑ m ∈ Finset.Icc 1 M, ‖f m‖ ^ 2 :=
  Finset.sum_le_sum fun m _ => truncAt_norm_sq_le x f m

/-- The truncation is supported on `[1, min M x]` when `f` is supported on
`[1, M]`. -/
theorem support_truncAt (x M : ℕ) (f : ℕ → ℂ)
    (hfsupp : ∀ m : ℕ, m ∉ Finset.Icc 1 M → f m = 0) :
    ∀ m : ℕ, m ∉ Finset.Icc 1 (min M x) → truncAt x f m = 0 := by
  intro m hm
  rw [Finset.mem_Icc, not_and_or] at hm
  by_cases hxm : m ≤ x
  · rw [truncAt_of_le x f hxm]
    apply hfsupp
    rw [Finset.mem_Icc, not_and_or]
    rcases hm with hm1 | hm2
    · exact Or.inl hm1
    · refine Or.inr ?_
      intro hle
      exact hm2 (le_min hle hxm)
  · exact truncAt_of_lt x f (not_le.mp hxm)

end SupportReduction

section Discretization

/-- **The integrality non-collision**: a natural number never equals a
half-integer — the reason the `y = 1` case of the Perron lemma never occurs
in the expansion, written out as exact content. -/
theorem half_int_ne_nat (y a : ℕ) : (a : ℝ) ≠ (y : ℝ) + 1/2 := by
  intro h
  have h2 : (2 : ℝ) * (a : ℝ) = 2 * ((y : ℝ) + 1/2) := by rw [h]
  have h3 : (2 : ℝ) * (a : ℝ) = 2 * (y : ℝ) + 1 := by
    rw [h2]
    ring
  have h4 : 2 * a = 2 * y + 1 := by
    have h5 : ((2 * a : ℕ) : ℝ) = ((2 * y + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [h3]
    exact_mod_cast h5
  omega

/-- **The integrality gap**: for naturals `a, y`, the orderings at `y` and at
the half-integer `y + 1/2` agree — the discretization step of the fixed
arrangement, exact. -/
theorem nat_le_iff_le_half (y a : ℕ) : a ≤ y ↔ (a : ℝ) ≤ (y : ℝ) + 1/2 := by
  constructor
  · intro h
    have h1 : (a : ℝ) ≤ (y : ℝ) := by exact_mod_cast h
    linarith
  · intro h
    by_contra hlt
    push_neg at hlt
    have hya : y + 1 ≤ a := hlt
    have h2 : (y : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hya
    linarith

/-- The real gap: a natural and a half-integer are at least `1/2` apart. -/
theorem half_int_gap (y a : ℕ) : (1:ℝ)/2 ≤ |(y:ℝ) + 1/2 - (a:ℝ)| := by
  rcases le_or_gt a y with h | h
  · have h1 : (a:ℝ) ≤ (y:ℝ) := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ (y:ℝ) + 1/2 - (a:ℝ))]
    linarith
  · have hya : y + 1 ≤ a := h
    have h1 : (y:ℝ) + 1 ≤ (a:ℝ) := by exact_mod_cast hya
    rw [abs_of_nonpos (by linarith : (y:ℝ) + 1/2 - (a:ℝ) ≤ 0)]
    linarith

/-- **The log-separation bound**, the case-split at `2Y` of the source's
compressed "`|log(y/mn)| ≫ 1/y`" written out in full: for the half-integer
`Y = y + 1/2` and positive natural `a`, `1/(4Y) ≤ |log(Y/a)|`. The regimes:
`A < Y` uses `log v ≤ v − 1` at `v = A/Y`; `Y < A` uses the dual inequality
`1 − 1/v ≤ log v` at `v = A/Y`, split at `2Y` for the denominator control. -/
theorem log_separation_half (y a : ℕ) (ha : 0 < a) :
    (1:ℝ)/(4 * ((y:ℝ) + 1/2)) ≤ |Real.log (((y:ℝ) + 1/2) / (a:ℝ))| := by
  set Y : ℝ := (y:ℝ) + 1/2 with hYdef
  have hY0 : (0:ℝ) < Y := by
    rw [hYdef]
    positivity
  have hYhalf : (1:ℝ)/2 ≤ Y := by
    rw [hYdef]
    have hynn : (0:ℝ) ≤ (y:ℝ) := Nat.cast_nonneg y
    linarith
  have hA0 : (0:ℝ) < (a:ℝ) := by exact_mod_cast ha
  have hne : (a:ℝ) ≠ Y := by
    rw [hYdef]
    exact half_int_ne_nat y a
  have hgap : (1:ℝ)/2 ≤ |Y - (a:ℝ)| := by
    rw [hYdef]
    exact half_int_gap y a
  have hlogge : ∀ v : ℝ, 0 < v → 1 - 1/v ≤ Real.log v := by
    intro v hv
    rw [one_div]
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hv)
    rw [Real.log_inv] at h1
    linarith
  have hqh : (1:ℝ)/(4*Y) ≤ 1/(2*Y) :=
    div_le_div_of_nonneg_left one_pos.le (by linarith) (by linarith)
  have hsign : Real.log (Y/(a:ℝ)) = -Real.log ((a:ℝ)/Y) := by
    have hinv : (Y/(a:ℝ)) = ((a:ℝ)/Y)⁻¹ := by
      field_simp
    rw [hinv, Real.log_inv]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- `A < Y`: the log is positive, bounded below through `log v ≤ v − 1`.
    have hA' : (0:ℝ) < (a:ℝ)/Y := div_pos hA0 hY0
    have h1 := Real.log_le_sub_one_of_pos hA'
    have h3 : (a:ℝ)/Y - 1 = ((a:ℝ) - Y)/Y := by field_simp
    have h2 : (Y - (a:ℝ))/Y ≤ Real.log (Y/(a:ℝ)) := by
      rw [hsign]
      have hid : (Y - (a:ℝ))/Y = 1 - (a:ℝ)/Y := by field_simp
      rw [hid]
      linarith [h1]
    have hgap' : (1:ℝ)/2 ≤ Y - (a:ℝ) := by
      have h4 : |Y - (a:ℝ)| = Y - (a:ℝ) := abs_of_pos (by linarith)
      rw [h4] at hgap
      exact hgap
    have h5 : ((1:ℝ)/2)/Y ≤ (Y - (a:ℝ))/Y :=
      (div_le_div_iff_of_pos_right hY0).mpr hgap'
    have hposlog : (0:ℝ) < Real.log (Y/(a:ℝ)) := by
      apply Real.log_pos
      rw [one_lt_div hA0]
      exact hlt
    rw [abs_of_pos hposlog]
    calc (1:ℝ)/(4*Y) ≤ 1/(2*Y) := hqh
      _ = ((1:ℝ)/2)/Y := by ring
      _ ≤ (Y - (a:ℝ))/Y := h5
      _ ≤ Real.log (Y/(a:ℝ)) := h2
  · -- `A > Y`: the log is negative; its absolute value is `log(A/Y)`.
    have hposlog : (0:ℝ) < Real.log ((a:ℝ)/Y) := by
      apply Real.log_pos
      rw [one_lt_div hY0]
      exact hgt
    have hneglog : Real.log (Y/(a:ℝ)) < 0 := by linarith [hposlog]
    rw [abs_of_neg hneglog, hsign, neg_neg]
    have hratio : (0:ℝ) < (a:ℝ)/Y := div_pos hA0 hY0
    have h1 := hlogge ((a:ℝ)/Y) hratio
    have hinv2 : 1/((a:ℝ)/Y) = Y/(a:ℝ) := by field_simp
    rw [hinv2] at h1
    have h2 : 1 - Y/(a:ℝ) = ((a:ℝ) - Y)/(a:ℝ) := by field_simp
    rw [h2] at h1
    have hgap' : (1:ℝ)/2 ≤ (a:ℝ) - Y := by
      have h5 : Y - (a:ℝ) < 0 := by linarith
      have h6 : |Y - (a:ℝ)| = -(Y - (a:ℝ)) := abs_of_neg h5
      rw [h6] at hgap
      linarith
    by_cases hA2 : (a:ℝ) ≤ 2*Y
    · -- near regime: `(A−Y)/A ≥ (1/2)/A ≥ (1/2)/(2Y) = 1/(4Y)`.
      have h7 : ((1:ℝ)/2)/(a:ℝ) ≤ ((a:ℝ) - Y)/(a:ℝ) :=
        (div_le_div_iff_of_pos_right hA0).mpr hgap'
      have h10 : (1/2)/(2*Y) ≤ (1/2)/(a:ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) hA0 hA2
      have h11 : (1:ℝ)/(4*Y) = (1/2)/(2*Y) := by ring
      have h8 : (1:ℝ)/(4*Y) ≤ ((1:ℝ)/2)/(a:ℝ) := by
        rw [h11]
        exact h10
      exact h8.trans (h7.trans h1)
    · -- far regime: `Y/A < 1/2`, so `(A−Y)/A = 1 − Y/A > 1/2 ≥ 1/(4Y)`.
      push_neg at hA2
      have hYA : Y/(a:ℝ) < 1/2 := by
        rw [div_lt_iff₀ hA0]
        linarith
      have h12 : (1:ℝ)/2 ≤ ((a:ℝ) - Y)/(a:ℝ) := by
        have h13 : ((a:ℝ) - Y)/(a:ℝ) = 1 - Y/(a:ℝ) := by field_simp
        rw [h13]
        linarith
      have h14 : (1:ℝ)/(4*Y) ≤ 1/2 :=
        div_le_div_of_nonneg_left one_pos.le (by norm_num) (by linarith)
      exact h14.trans (h12.trans h1)

/-- **The numerator bound**: with `α = 1/log x` and `Y ≤ x + 1/2`, the error
numerator `(Y/a)^α` is at most `e²` — the exact content of the source's
"`(y/mn)^α ≪ 1`", through `log(Y/a) ≤ log(x²) = 2 log x`. -/
theorem numerator_bound (x : ℕ) (hx : 2 ≤ x) {y : ℕ} (hyx : y ≤ x) (a : ℕ) (ha : 1 ≤ a) :
    Real.exp ((1/Real.log (x:ℝ)) * Real.log (((y:ℝ) + 1/2) / (a:ℝ))) ≤ Real.exp 2 := by
  have hxR : (2:ℝ) ≤ (x:ℝ) := by exact_mod_cast hx
  have hxpos : (0:ℝ) < (x:ℝ) := by linarith
  have hxlog : (0:ℝ) < Real.log (x:ℝ) := by
    apply Real.log_pos
    linarith
  have hα : (0:ℝ) < 1/Real.log (x:ℝ) := by positivity
  set Y : ℝ := (y:ℝ) + 1/2 with hYdef
  have hY0 : (0:ℝ) < Y := by
    rw [hYdef]
    positivity
  have hA0 : (0:ℝ) < (a:ℝ) := by exact_mod_cast ha
  have hYle : Y ≤ (x:ℝ) + 1/2 := by
    rw [hYdef]
    have h1 : (y:ℝ) ≤ (x:ℝ) := by exact_mod_cast hyx
    linarith
  have hlogchain : Real.log (Y/(a:ℝ)) ≤ 2 * Real.log (x:ℝ) := by
    have haR : (1:ℝ) ≤ (a:ℝ) := by exact_mod_cast ha
    have hYA : Y/(a:ℝ) ≤ Y := by
      rw [div_le_iff₀ hA0]
      have h2 : Y * 1 ≤ Y * (a:ℝ) := mul_le_mul_of_nonneg_left haR hY0.le
      rw [mul_one] at h2
      exact h2
    have hstep1 : Real.log (Y/(a:ℝ)) ≤ Real.log Y :=
      Real.log_le_log (div_pos hY0 hA0) hYA
    have hstep2 : Real.log Y ≤ Real.log ((x:ℝ) + 1/2) :=
      Real.log_le_log hY0 hYle
    have hstep3 : Real.log ((x:ℝ) + 1/2) ≤ Real.log ((x:ℝ)^2) := by
      apply Real.log_le_log (by linarith)
      have h2 : (x:ℝ) + 1/2 ≤ 2*(x:ℝ) := by linarith
      have h3 : 2*(x:ℝ) ≤ (x:ℝ)*(x:ℝ) :=
        mul_le_mul_of_nonneg_right hxR (by linarith)
      have h4 : (x:ℝ)^2 = (x:ℝ)*(x:ℝ) := by ring
      linarith [h3]
    have hstep4 : Real.log ((x:ℝ)^2) = 2 * Real.log (x:ℝ) := by
      have h1 : (x:ℝ)^2 = (x:ℝ)*(x:ℝ) := by ring
      rw [h1, Real.log_mul (ne_of_gt hxpos) (ne_of_gt hxpos)]
      ring
    linarith [hstep1, hstep2, hstep3]
  have hfinal : (1/Real.log (x:ℝ)) * Real.log (Y/(a:ℝ)) ≤ 2 := by
    have h1 : (1/Real.log (x:ℝ)) * Real.log (Y/(a:ℝ)) ≤
        (1/Real.log (x:ℝ)) * (2 * Real.log (x:ℝ)) :=
      mul_le_mul_of_nonneg_left hlogchain hα.le
    have h2 : (1/Real.log (x:ℝ)) * (2 * Real.log (x:ℝ)) = 2 := by
      field_simp
    calc (1/Real.log (x:ℝ)) * Real.log (Y/(a:ℝ))
        ≤ (1/Real.log (x:ℝ)) * (2 * Real.log (x:ℝ)) := h1
      _ = 2 := h2
  exact Real.exp_le_exp.mpr hfinal

end Discretization

section Rearrangement

/-- **The hyperbola region** `{(m,n) : 1 ≤ mn ≤ y}` as a finite set — the
biUnion of divisor antidiagonals, the finite-set form of the source's
hyperbola-method rearrangement. -/
noncomputable def hyperbolaRegion (y : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (y + 1)).biUnion Nat.divisorsAntidiagonal

/-- Membership in the hyperbola region: positive product at most `y`. -/
theorem mem_hyperbolaRegion {y : ℕ} {p : ℕ × ℕ} :
    p ∈ hyperbolaRegion y ↔ 1 ≤ p.1 * p.2 ∧ p.1 * p.2 ≤ y := by
  rw [hyperbolaRegion, Finset.mem_biUnion]
  constructor
  · intro h
    rcases h with ⟨n', hn', hp⟩
    rw [Nat.mem_divisorsAntidiagonal] at hp
    have hn'y : n' ≤ y := by
      have hlt : n' < y + 1 := Finset.mem_range.mp hn'
      omega
    omega
  · intro h
    exact ⟨p.1 * p.2, Finset.mem_range.mpr (by omega),
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, by omega⟩⟩

/-- The divisor antidiagonals are pairwise disjoint — the product value is
determined by the pair. -/
theorem divisorsAntidiagonal_pairwiseDisjoint (y : ℕ) :
    (↑(Finset.range (y + 1)) : Set ℕ).PairwiseDisjoint Nat.divisorsAntidiagonal := by
  intro a _ b _ hab
  show Disjoint (Nat.divisorsAntidiagonal a) (Nat.divisorsAntidiagonal b)
  rw [Finset.disjoint_left]
  intro p hpa hpb
  rw [Nat.mem_divisorsAntidiagonal] at hpa hpb
  exact hab (hpa.1.symm.trans hpb.1)

/-- **The hyperbola rearrangement**: the truncated convolution character sum
equals the rectangle double sum with the product-cutoff indicator — the
finite algebra at the heart of Theorem 26.6's opening move, exact content.
The character factor stays un-split as `χ(mn)`; the factorization into
`χ(m)χ(n)` happens at the twisted-sum stage downstream. -/
theorem convC_truncated_eq_double_sum (q y M N : ℕ) (f g : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q)
    (hf : ∀ m : ℕ, m ∉ Finset.Icc 1 M → f m = 0)
    (hg : ∀ n : ℕ, n ∉ Finset.Icc 1 N → g n = 0) :
    ∑ n' ∈ Finset.range (y + 1), dirichletConvC f g n' * χ (n' : ZMod q) =
      ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
        f m * g n * χ ((m * n : ℕ) : ZMod q) * (if m * n ≤ y then 1 else 0) := by
  classical
  -- The fiberwise expansion of the convolution into antidiagonal pairs.
  have hfiber : ∀ n' ∈ Finset.range (y + 1),
      dirichletConvC f g n' * χ (n' : ZMod q)
        = ∑ p ∈ n'.divisorsAntidiagonal, f p.1 * g p.2 * χ (n' : ZMod q) := by
    intro n' _
    rw [dirichletConvC, Finset.sum_mul,
      ← Nat.sum_divisorsAntidiagonal (fun a b => f a * g b * χ (n' : ZMod q))]
  -- Within each fiber, the character argument is the product.
  have hprod : ∀ n' ∈ Finset.range (y + 1),
      (∑ p ∈ n'.divisorsAntidiagonal, f p.1 * g p.2 * χ (n' : ZMod q))
        = ∑ p ∈ n'.divisorsAntidiagonal,
            f p.1 * g p.2 * χ ((p.1 * p.2 : ℕ) : ZMod q) := by
    intro n' _
    apply Finset.sum_congr rfl
    intro p hp
    rw [Nat.mem_divisorsAntidiagonal] at hp
    rw [← hp.1]
  -- The rectangle comparison pieces.
  have hsub : (Finset.Icc 1 M ×ˢ Finset.Icc 1 N).filter (fun p => p.1 * p.2 ≤ y)
      ⊆ hyperbolaRegion y := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [mem_hyperbolaRegion]
    have hm1 : 1 ≤ p.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hp.1).1).1
    have hn1 : 1 ≤ p.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp hp.1).2).1
    refine ⟨?_, hp.2⟩
    calc 1 = 1 * 1 := rfl
      _ ≤ p.1 * p.2 := Nat.mul_le_mul hm1 hn1
  have hvanish : ∀ p ∈ hyperbolaRegion y,
      p ∉ (Finset.Icc 1 M ×ˢ Finset.Icc 1 N).filter (fun p => p.1 * p.2 ≤ y) →
      f p.1 * g p.2 * χ ((p.1 * p.2 : ℕ) : ZMod q) = 0 := by
    intro p hp hpnot
    rw [mem_hyperbolaRegion] at hp
    rw [Finset.mem_filter] at hpnot
    push_neg at hpnot
    by_cases hm : p.1 ∈ Finset.Icc 1 M
    · by_cases hn : p.2 ∈ Finset.Icc 1 N
      · exfalso
        exact absurd hp.2 (not_le_of_gt (hpnot (Finset.mem_product.mpr ⟨hm, hn⟩)))
      · have hg0 : g p.2 = 0 := hg p.2 hn
        rw [hg0]
        ring
    · have hf0 : f p.1 = 0 := hf p.1 hm
      rw [hf0]
      ring
  -- The assembly.
  calc ∑ n' ∈ Finset.range (y + 1), dirichletConvC f g n' * χ (n' : ZMod q)
      = ∑ n' ∈ Finset.range (y + 1), ∑ p ∈ n'.divisorsAntidiagonal,
          f p.1 * g p.2 * χ (n' : ZMod q) :=
        Finset.sum_congr rfl hfiber
    _ = ∑ n' ∈ Finset.range (y + 1), ∑ p ∈ n'.divisorsAntidiagonal,
          f p.1 * g p.2 * χ ((p.1 * p.2 : ℕ) : ZMod q) :=
        Finset.sum_congr rfl hprod
    _ = ∑ p ∈ hyperbolaRegion y, f p.1 * g p.2 * χ ((p.1 * p.2 : ℕ) : ZMod q) := by
        rw [hyperbolaRegion]
        exact (Finset.sum_biUnion (divisorsAntidiagonal_pairwiseDisjoint y)).symm
    _ = ∑ p ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 N).filter (fun p => p.1 * p.2 ≤ y),
          f p.1 * g p.2 * χ ((p.1 * p.2 : ℕ) : ZMod q) :=
        (Finset.sum_subset hsub hvanish).symm
    _ = ∑ p ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 N,
          (if p.1 * p.2 ≤ y then f p.1 * g p.2 * χ ((p.1 * p.2 : ℕ) : ZMod q) else 0) :=
        Finset.sum_filter _ _
    _ = ∑ p ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 N,
          f p.1 * g p.2 * χ ((p.1 * p.2 : ℕ) : ZMod q) *
            (if p.1 * p.2 ≤ y then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro p _
        by_cases hpred : p.1 * p.2 ≤ y
        · simp only [hpred, ite_true, mul_one]
        · simp only [hpred, ite_false, mul_zero]
    _ = ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
          f m * g n * χ ((m * n : ℕ) : ZMod q) * (if m * n ≤ y then 1 else 0) :=
        Finset.sum_product _ _ _

end Rearrangement

section TwistedSums

/-- **The twist factor** `m^{-(α+it)}` in real-exponential representation —
no complex-power machinery, exactly the numerator factor of
`perronIntegrand` at the ratio `mn/Y` after the log-separation of variables. -/
noncomputable def twistExp (α t : ℝ) (m : ℕ) : ℂ :=
  Complex.exp (-((α : ℂ) + t * Complex.I) * (Real.log (m : ℝ) : ℂ))

/-- **The twisted sum** `F_t(χ) = Σ_{m ≤ M} f(m)χ(m)/m^{α+it}` of the fixed
arrangement — a plain finite sum with the twist in real-exponential
representation. -/
noncomputable def twistedF (q M : ℕ) (α t : ℝ) (f : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ m ∈ Finset.Icc 1 M, f m * χ (m : ZMod q) * twistExp α t m

/-- **The twisted sum** `G_t(χ)` for the second factor. -/
noncomputable def twistedG (q N : ℕ) (α t : ℝ) (g : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, g n * χ (n : ZMod q) * twistExp α t n

/-- The three-factor exponential split, written out once for reuse. -/
theorem complex_exp_three (a b c : ℂ) :
    Complex.exp (a + b + c) = Complex.exp a * Complex.exp b * Complex.exp c := by
  rw [Complex.exp_add, Complex.exp_add]

/-- **The numerator separation of variables** — the exact algebra behind
`(Y/mn)^{α+it} = Y^{α+it}·m^{-(α+it)}·n^{-(α+it)}` in real-exponential
representation: the per-pair Perron integrand at the ratio `mn/Y` factors
into a pair-independent `Y`-part times the two twist factors. This is the
step that makes the double sum factorize. -/
theorem perronIntegrand_factorization (y m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (α t : ℝ) :
    perronIntegrand (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2)) ((α : ℂ) + t * Complex.I)
      = Complex.exp (((α : ℂ) + t * Complex.I) * (Real.log ((y : ℝ) + 1/2) : ℂ)) /
          ((α : ℂ) + t * Complex.I) * twistExp α t m * twistExp α t n := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by
    have h1 : 0 < m := hm
    exact_mod_cast h1
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have h1 : 0 < n := hn
    exact_mod_cast h1
  have hcast : ((m * n : ℕ) : ℝ) = (m : ℝ) * (n : ℝ) := Nat.cast_mul m n
  have hmnnz : ((m * n : ℕ) : ℝ) ≠ 0 := by
    rw [hcast]
    exact mul_ne_zero (ne_of_gt hmpos) (ne_of_gt hnpos)
  have hYpos : (0 : ℝ) < (y : ℝ) + 1/2 := by
    have hym : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg y
    linarith
  have hYne : ((y : ℝ) + 1/2) ≠ 0 := ne_of_gt hYpos
  have hlog : Real.log (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2))
      = Real.log (m : ℝ) + Real.log (n : ℝ) - Real.log ((y : ℝ) + 1/2) := by
    rw [Real.log_div hmnnz hYne, hcast, Real.log_mul (ne_of_gt hmpos) (ne_of_gt hnpos)]
  have keyid : -((α : ℂ) + t * Complex.I) *
        (Real.log (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2)) : ℂ)
      = ((α : ℂ) + t * Complex.I) * (Real.log ((y : ℝ) + 1/2) : ℂ) +
        (-((α : ℂ) + t * Complex.I) * (Real.log (m : ℝ) : ℂ)) +
        (-((α : ℂ) + t * Complex.I) * (Real.log (n : ℝ) : ℂ)) := by
    rw [hlog]
    push_cast
    ring
  rw [perronIntegrand, keyid, complex_exp_three, twistExp, twistExp]
  ring

end TwistedSums


/-- **The character splits over the product**: `χ(mn) = χ(m)χ(n)` with the
nat cast inside — the multiplicativity step of the factorization. -/
theorem char_mul_cast (q : ℕ) (χ : DirichletCharacter ℂ q) (m n : ℕ) :
    χ ((m * n : ℕ) : ZMod q) = χ (m : ZMod q) * χ (n : ZMod q) := by
  have hcast : ((m * n : ℕ) : ZMod q) = (m : ZMod q) * (n : ZMod q) := by
    exact_mod_cast Nat.cast_mul m n
  rw [hcast, map_mul]

/-- **The rectangle factorization** — at each `t`, the per-pair integrand
double sum factorizes exactly into the product of the two twisted sums times
the pair-independent `Y`-numerator over `α+it`. The finite-algebra heart of
equation (26.12)'s main term. -/
theorem rectangle_factorization (q M N y : ℕ) (f g : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) (α t : ℝ) :
    ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
        f m * g n * χ ((m * n : ℕ) : ZMod q) *
          perronIntegrand (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2)) ((α : ℂ) + t * Complex.I)
      = twistedF q M α t f χ * twistedG q N α t g χ *
          (Complex.exp (((α : ℂ) + t * Complex.I) * (Real.log ((y : ℝ) + 1/2) : ℂ)) /
            ((α : ℂ) + t * Complex.I)) := by
  have hterm : ∀ m ∈ Finset.Icc 1 M, ∀ n ∈ Finset.Icc 1 N,
      f m * g n * χ ((m * n : ℕ) : ZMod q) *
          perronIntegrand (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2)) ((α : ℂ) + t * Complex.I)
        = (Complex.exp (((α : ℂ) + t * Complex.I) * (Real.log ((y : ℝ) + 1/2) : ℂ)) /
            ((α : ℂ) + t * Complex.I) * (f m * χ (m : ZMod q) * twistExp α t m)) *
            (g n * χ (n : ZMod q) * twistExp α t n) := by
    intro m hm n hn
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    rw [perronIntegrand_factorization y m n hm1 hn1 α t, char_mul_cast]
    ring
  rw [Finset.sum_congr rfl (fun m hm => Finset.sum_congr rfl (fun n hn => hterm m hm n hn)),
    ← Finset.sum_mul_sum, ← Finset.mul_sum]
  rw [twistedF, twistedG]
  ring

section ExpansionError

/-- **The indicator conversion**: the natural cutoff `a ≤ y` agrees with the
real ratio cutoff `a/Y < 1` at the half-integer — the pointwise bridge from
the rearranged sum to the Perron input. -/
theorem indicator_eq_ratio_ite (y a : ℕ) :
    (if a ≤ y then (1 : ℂ) else 0) = (if ((a : ℝ) / ((y : ℝ) + 1/2)) < 1 then (1 : ℂ) else 0) := by
  have hYpos : (0 : ℝ) < (y : ℝ) + 1/2 := by
    have hym : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg y
    linarith
  have heq : (a ≤ y) ↔ ((a : ℝ) / ((y : ℝ) + 1/2)) < 1 := by
    rw [div_lt_one hYpos]
    constructor
    · intro h
      have h1 : (a : ℝ) ≤ (y : ℝ) := by exact_mod_cast h
      linarith
    · intro h
      by_contra hc
      have hlt : y < a := by omega
      have h2 : (y : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hlt
      linarith
  by_cases h : a ≤ y
  · rw [ite_eq_left h, ite_eq_left (heq.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun hlt => h (heq.mpr hlt))]

/-- **The per-pair Perron error bound** — the verbatim application of
`perron_lemma` at `α = 1/log x`, `T = x²`, ratio `mn/Y`, simplified through
the discretization bounds: the numerator `(Y/mn)^{1/log x}` is at most `e²`
and the log-separation is at least `1/(4Y)`, so each pair's error is at most
`8e²Y/x²`. The ratio is never `1` (the integrality non-collision), so
`perron_lemma` applies unconditionally. -/
theorem per_pair_perron_error (x y m n : ℕ) (hx : 2 ≤ x) (hyx : y ≤ x)
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ‖(if m * n ≤ y then (1 : ℂ) else 0) -
        perronMean (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2)) (1 / Real.log (x : ℝ)) ((x : ℝ) ^ 2)‖
      ≤ 8 * Real.exp 2 * ((y : ℝ) + 1/2) / (x : ℝ) ^ 2 := by
  have hxR : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
  have hxne : (x : ℝ) ≠ 0 := ne_of_gt hxpos
  have hxlog : (0 : ℝ) < Real.log (x : ℝ) := by
    apply Real.log_pos
    linarith
  have hα : (0 : ℝ) < 1 / Real.log (x : ℝ) := by positivity
  have hT : (1 : ℝ) ≤ (x : ℝ) ^ 2 := by nlinarith [hxR]
  have hmposR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hnposR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcast : ((m * n : ℕ) : ℝ) = (m : ℝ) * (n : ℝ) := Nat.cast_mul m n
  have hmnpos : (0 : ℝ) < ((m * n : ℕ) : ℝ) := by
    rw [hcast]
    positivity
  have hmnne : ((m * n : ℕ) : ℝ) ≠ 0 := ne_of_gt hmnpos
  have hYpos : (0 : ℝ) < (y : ℝ) + 1/2 := by
    have hym : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg y
    linarith
  have hYne : ((y : ℝ) + 1/2) ≠ 0 := ne_of_gt hYpos
  have hratiopos : (0 : ℝ) < ((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2) := div_pos hmnpos hYpos
  have hratione : ((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2) ≠ 1 := by
    intro h1
    have key := half_int_ne_nat y (m * n)
    apply key
    have h2 : ((m * n : ℕ) : ℝ) = (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2)) * ((y : ℝ) + 1/2) := by
      rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hYne, mul_one]
    rw [h1] at h2
    linarith [h2]
  -- The numerator simplification: the exponent sign flip and the `e²` bound.
  have hexpflip : -(1 / Real.log (x : ℝ)) * Real.log (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2))
      = (1 / Real.log (x : ℝ)) * Real.log (((y : ℝ) + 1/2) / ((m * n : ℕ) : ℝ)) := by
    have hlogflip : Real.log (((y : ℝ) + 1/2) / ((m * n : ℕ) : ℝ))
        = -Real.log (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2)) := by
      rw [Real.log_div hYne hmnne, Real.log_div hmnne hYne]
      ring
    rw [hlogflip]
    ring
  have hmn1 : 1 ≤ m * n := Nat.mul_le_mul hm hn
  have hnum := numerator_bound x hx hyx (m * n) hmn1
  have hexpbound : Real.exp (-(1 / Real.log (x : ℝ)) *
        Real.log (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2))) ≤ Real.exp 2 := by
    rw [hexpflip]
    exact hnum
  -- The log-separation in the needed sign.
  have hlogflip2 : Real.log (((y : ℝ) + 1/2) / ((m * n : ℕ) : ℝ))
      = -Real.log (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2)) := by
    rw [Real.log_div hYne hmnne, Real.log_div hmnne hYne]
    ring
  have hsep0 := log_separation_half y (m * n) hmn1
  have hsep : (1 : ℝ) / (4 * ((y : ℝ) + 1/2))
      ≤ |Real.log (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2))| := by
    rw [hlogflip2, abs_neg] at hsep0
    exact hsep0
  -- The denominator chain.
  have hlogpos : (0 : ℝ) < |Real.log (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2))| := by
    have h1 : 0 < (1 : ℝ) / (4 * ((y : ℝ) + 1/2)) := by positivity
    linarith [hsep]
  have hden0 : (x : ℝ) ^ 2 * (1 / (4 * ((y : ℝ) + 1/2)))
      ≤ (x : ℝ) ^ 2 * |Real.log (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2))| := by
    apply mul_le_mul_of_nonneg_left hsep
    positivity
  have hden : (x : ℝ) ^ 2 * (1 / (4 * ((y : ℝ) + 1/2)))
      ≤ max 1 ((x : ℝ) ^ 2 * |Real.log (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2))|) :=
    hden0.trans (le_max_right _ _)
  have hmaxpos : (0 : ℝ) < max 1 ((x : ℝ) ^ 2 *
      |Real.log (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2))|) :=
    lt_of_lt_of_le one_pos (le_max_left _ _)
  have he2 : (0 : ℝ) ≤ 2 * Real.exp 2 := by positivity
  have hD'pos : (0 : ℝ) < (x : ℝ) ^ 2 * (1 / (4 * ((y : ℝ) + 1/2))) := by positivity
  -- The main chain.
  have hp := perron_lemma (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2)) (1 / Real.log (x : ℝ))
    ((x : ℝ) ^ 2) hratiopos hratione hα hT
  rw [indicator_eq_ratio_ite y (m * n), norm_sub_rev]
  calc ‖perronMean (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2)) (1 / Real.log (x : ℝ)) ((x : ℝ) ^ 2) -
        if ((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2) < 1 then (1 : ℂ) else 0‖
      ≤ 2 * Real.exp (-(1 / Real.log (x : ℝ)) *
          Real.log (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2))) /
        max 1 ((x : ℝ) ^ 2 * |Real.log (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2))|) := hp
    _ ≤ 2 * Real.exp 2 / max 1 ((x : ℝ) ^ 2 *
          |Real.log (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2))|) := by
        apply (div_le_div_iff_of_pos_right hmaxpos).mpr
        apply mul_le_mul_of_nonneg_left hexpbound
        norm_num
    _ ≤ 2 * Real.exp 2 / ((x : ℝ) ^ 2 * (1 / (4 * ((y : ℝ) + 1/2)))) :=
        div_le_div_of_nonneg_left he2 hD'pos hden
    _ = 8 * Real.exp 2 * ((y : ℝ) + 1/2) / (x : ℝ) ^ 2 := by
        have h4Yne : 4 * ((y : ℝ) + 1/2) ≠ 0 := by positivity
        have hx2ne : (x : ℝ) ^ 2 ≠ 0 := by positivity
        field_simp
        ring

end ExpansionError

section InterchangeAssembly

/-- **Continuity of the Perron integrand in the real parameter** — the path
`t ↦ α + it` never hits the origin when `α > 0`, since its real part is
`α`. Proved through the decomposition into the inverse part and the globally
continuous removable part, the integrability input of the sum–integral
interchange. -/
theorem perronIntegrand_continuous_in_t (y0 α : ℝ) (hα : 0 < α) :
    Continuous fun t : ℝ => perronIntegrand y0 ((α : ℂ) + t * Complex.I) := by
  have hpath : Continuous fun t : ℝ => ((α : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
  have hne : ∀ t : ℝ, ((α : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro t
    apply perron_ne_zero_of_re_pos hα
    have hre : (((α : ℂ) + (t : ℂ) * Complex.I).re) = α := by
      simp [Complex.add_re, Complex.mul_re]
    exact le_of_eq hre.symm
  have h1 : Continuous fun t : ℝ => (((α : ℂ) + (t : ℂ) * Complex.I))⁻¹ := hpath.inv₀ hne
  have h2 : Continuous fun t : ℝ => perronRemovable y0 ((α : ℂ) + (t : ℂ) * Complex.I) :=
    (continuous_perronRemovable y0).comp hpath
  have h3 : Continuous fun t : ℝ =>
      (((α : ℂ) + (t : ℂ) * Complex.I))⁻¹ + perronRemovable y0 ((α : ℂ) + (t : ℂ) * Complex.I) :=
    h1.add h2
  have hsplit : ∀ t : ℝ, perronIntegrand y0 ((α : ℂ) + t * Complex.I)
      = (((α : ℂ) + (t : ℂ) * Complex.I))⁻¹ + perronRemovable y0 ((α : ℂ) + (t : ℂ) * Complex.I) := by
    intro t
    rw [perronIntegrand_eq_inv_add_removable y0 (hne t), one_div]
  have hfun : (fun t : ℝ => perronIntegrand y0 ((α : ℂ) + t * Complex.I))
      = (fun t : ℝ => (((α : ℂ) + (t : ℂ) * Complex.I))⁻¹ +
          perronRemovable y0 ((α : ℂ) + (t : ℂ) * Complex.I)) :=
    funext fun t => hsplit t
  rw [hfun]
  exact h3

/-- **The sum–integral interchange**: the main term — the rectangle sum of
the pair terms weighted by `perronMean` — is exactly `(2π)⁻¹` times the
integral of the factorized twisted-sum product. Equation (26.12)'s main
term, exact. -/
theorem mainTerm_eq_integral (q M N x y : ℕ) (hx : 2 ≤ x) (f g : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) :
    ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
        f m * g n * χ ((m * n : ℕ) : ZMod q) *
          perronMean (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2)) (1 / Real.log (x : ℝ)) ((x : ℝ) ^ 2)
      = (∫ t in (-((x : ℝ) ^ 2))..((x : ℝ) ^ 2),
          twistedF q M (1 / Real.log (x : ℝ)) t f χ *
            twistedG q N (1 / Real.log (x : ℝ)) t g χ *
            (Complex.exp (((1 / Real.log (x : ℝ) : ℝ) + t * Complex.I) *
                (Real.log ((y : ℝ) + 1/2) : ℂ)) /
              (((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I))) / (2 * Real.pi) := by
  have hxR : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hxlog : (0 : ℝ) < Real.log (x : ℝ) := Real.log_pos (by linarith)
  have hα : (0 : ℝ) < 1 / Real.log (x : ℝ) := by positivity
  -- integrability of each pair integrand
  have hint : ∀ m ∈ Finset.Icc 1 M, ∀ n ∈ Finset.Icc 1 N,
      IntervalIntegrable (fun t : ℝ =>
          f m * g n * χ ((m * n : ℕ) : ZMod q) *
            perronIntegrand (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2))
              (((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I))
        MeasureTheory.volume (-((x : ℝ) ^ 2)) ((x : ℝ) ^ 2) := by
    intro m _ n _
    exact (continuous_const.mul
      (perronIntegrand_continuous_in_t _ _ hα)).intervalIntegrable _ _
  -- integrability of the inner sums, converted to the pointwise-lambda form
  have hint2 : ∀ m ∈ Finset.Icc 1 M,
      IntervalIntegrable (fun t : ℝ =>
          ∑ n ∈ Finset.Icc 1 N,
            f m * g n * χ ((m * n : ℕ) : ZMod q) *
              perronIntegrand (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2))
                (((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I))
        MeasureTheory.volume (-((x : ℝ) ^ 2)) ((x : ℝ) ^ 2) := by
    intro m hm
    have hsum := IntervalIntegrable.sum (Finset.Icc 1 N) (fun n hn => hint m hm n hn)
    have heq : (∑ n ∈ Finset.Icc 1 N, fun t : ℝ =>
          f m * g n * χ ((m * n : ℕ) : ZMod q) *
            perronIntegrand (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2))
              (((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I))
        = (fun t : ℝ => ∑ n ∈ Finset.Icc 1 N,
            f m * g n * χ ((m * n : ℕ) : ZMod q) *
              perronIntegrand (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2))
                (((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I)) := by
      funext t
      rw [Finset.sum_apply]
    rw [← heq]
    exact hsum
  -- per-pair: move the coefficient inside the integral
  have hpair : ∀ m ∈ Finset.Icc 1 M, ∀ n ∈ Finset.Icc 1 N,
      f m * g n * χ ((m * n : ℕ) : ZMod q) *
          perronMean (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2)) (1 / Real.log (x : ℝ)) ((x : ℝ) ^ 2)
        = (∫ t in (-((x : ℝ) ^ 2))..((x : ℝ) ^ 2),
            f m * g n * χ ((m * n : ℕ) : ZMod q) *
              perronIntegrand (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2))
                (((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I)) / (2 * Real.pi) := by
    intro m _ n _
    calc f m * g n * χ ((m * n : ℕ) : ZMod q) *
          perronMean (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2)) (1 / Real.log (x : ℝ)) ((x : ℝ) ^ 2)
        = f m * g n * χ ((m * n : ℕ) : ZMod q) *
            ((∫ t in (-((x : ℝ) ^ 2))..((x : ℝ) ^ 2),
              perronIntegrand (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2))
                (((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I)) / (2 * Real.pi)) := rfl
      _ = (f m * g n * χ ((m * n : ℕ) : ZMod q) *
            ∫ t in (-((x : ℝ) ^ 2))..((x : ℝ) ^ 2),
              perronIntegrand (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2))
                (((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I)) / (2 * Real.pi) := by
          ring
      _ = (∫ t in (-((x : ℝ) ^ 2))..((x : ℝ) ^ 2),
            f m * g n * χ ((m * n : ℕ) : ZMod q) *
              perronIntegrand (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2))
                (((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I)) / (2 * Real.pi) := by
          congr 1
          exact (intervalIntegral.integral_const_mul _ _).symm
  -- the assembly
  calc ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
        f m * g n * χ ((m * n : ℕ) : ZMod q) *
          perronMean (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2)) (1 / Real.log (x : ℝ)) ((x : ℝ) ^ 2)
      = ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
          (∫ t in (-((x : ℝ) ^ 2))..((x : ℝ) ^ 2),
            f m * g n * χ ((m * n : ℕ) : ZMod q) *
              perronIntegrand (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2))
                (((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I)) / (2 * Real.pi) := by
        apply Finset.sum_congr rfl
        intro m hm
        apply Finset.sum_congr rfl
        intro n hn
        exact hpair m hm n hn
    _ = (∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
          ∫ t in (-((x : ℝ) ^ 2))..((x : ℝ) ^ 2),
            f m * g n * χ ((m * n : ℕ) : ZMod q) *
              perronIntegrand (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2))
                (((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I)) / (2 * Real.pi) := by
        exact (Finset.sum_congr rfl (fun m _ => (Finset.sum_div _ _ _).symm)).trans (Finset.sum_div _ _ _).symm
    _ = (∫ t in (-((x : ℝ) ^ 2))..((x : ℝ) ^ 2),
          ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
            f m * g n * χ ((m * n : ℕ) : ZMod q) *
              perronIntegrand (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2))
                (((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I)) / (2 * Real.pi) := by
        congr 1
        have hinner : ∀ m ∈ Finset.Icc 1 M,
            (∑ n ∈ Finset.Icc 1 N,
              ∫ t in (-((x : ℝ) ^ 2))..((x : ℝ) ^ 2),
                f m * g n * χ ((m * n : ℕ) : ZMod q) *
                  perronIntegrand (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2))
                    (((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I))
            = ∫ t in (-((x : ℝ) ^ 2))..((x : ℝ) ^ 2),
              ∑ n ∈ Finset.Icc 1 N,
                f m * g n * χ ((m * n : ℕ) : ZMod q) *
                  perronIntegrand (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2))
                    (((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I) := by
          intro m hm
          exact (intervalIntegral.integral_finsetSum
            (f := fun n => fun t : ℝ =>
              f m * g n * χ ((m * n : ℕ) : ZMod q) *
                perronIntegrand (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2))
                  (((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I))
            (fun n hn => hint m hm n hn)).symm
        have houter : (∑ m ∈ Finset.Icc 1 M,
            ∫ t in (-((x : ℝ) ^ 2))..((x : ℝ) ^ 2),
              ∑ n ∈ Finset.Icc 1 N,
                f m * g n * χ ((m * n : ℕ) : ZMod q) *
                  perronIntegrand (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2))
                    (((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I))
            = ∫ t in (-((x : ℝ) ^ 2))..((x : ℝ) ^ 2),
              ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
                f m * g n * χ ((m * n : ℕ) : ZMod q) *
                  perronIntegrand (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2))
                    (((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I) := by
          exact (intervalIntegral.integral_finsetSum
            (f := fun m => fun t : ℝ =>
              ∑ n ∈ Finset.Icc 1 N,
                f m * g n * χ ((m * n : ℕ) : ZMod q) *
                  perronIntegrand (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2))
                    (((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I))
(fun m hm => hint2 m hm)).symm
        exact (Finset.sum_congr rfl hinner).trans houter
    _ = (∫ t in (-((x : ℝ) ^ 2))..((x : ℝ) ^ 2),
          twistedF q M (1 / Real.log (x : ℝ)) t f χ *
            twistedG q N (1 / Real.log (x : ℝ)) t g χ *
            (Complex.exp (((1 / Real.log (x : ℝ) : ℝ) + t * Complex.I) *
                (Real.log ((y : ℝ) + 1/2) : ℂ)) /
              (((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I))) / (2 * Real.pi) := by
        congr 1
        apply intervalIntegral.integral_congr
        intro t _
        exact rectangle_factorization q M N y f g χ (1 / Real.log (x : ℝ)) t

end InterchangeAssembly

section ErrorSumAssembly

/-- **The error-sum bound**: the total Perron-approximation error over the
rectangle is at most `(8e²Y/x²)·(Σ‖f‖)·(Σ‖g‖)` — the explicit constant
behind the source's `O(x⁻¹ Σ_m |f(m)| Σ_n |g(n)|)`, with the `y`-dependence
kept exact at this stage. -/
theorem expansion_error_norm_le (q M N x y : ℕ) (hx : 2 ≤ x) (hyx : y ≤ x)
    (f g : ℕ → ℂ) (χ : DirichletCharacter ℂ q) :
    ‖∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
        f m * g n * χ ((m * n : ℕ) : ZMod q) *
          ((if m * n ≤ y then (1 : ℂ) else 0) -
            perronMean (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2)) (1 / Real.log (x : ℝ)) ((x : ℝ) ^ 2))‖
      ≤ (8 * Real.exp 2 * ((y : ℝ) + 1/2) / (x : ℝ) ^ 2) *
          (∑ m ∈ Finset.Icc 1 M, ‖f m‖) * (∑ n ∈ Finset.Icc 1 N, ‖g n‖) := by
  set c : ℝ := 8 * Real.exp 2 * ((y : ℝ) + 1/2) / (x : ℝ) ^ 2 with hcdef
  have hterm : ∀ m ∈ Finset.Icc 1 M, ∀ n ∈ Finset.Icc 1 N,
      ‖f m * g n * χ ((m * n : ℕ) : ZMod q) *
          ((if m * n ≤ y then (1 : ℂ) else 0) -
            perronMean (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2)) (1 / Real.log (x : ℝ)) ((x : ℝ) ^ 2))‖
        ≤ ‖f m‖ * ‖g n‖ * c := by
    intro m hm n hn
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hd := per_pair_perron_error x y m n hx hyx hm1 hn1
    have hχ : ‖χ ((m * n : ℕ) : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
    rw [← hcdef] at hd
    have h1 : ‖χ ((m * n : ℕ) : ZMod q)‖ *
          ‖(if m * n ≤ y then (1 : ℂ) else 0) -
            perronMean (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2)) (1 / Real.log (x : ℝ)) ((x : ℝ) ^ 2)‖
        ≤ 1 * c :=
      mul_le_mul hχ hd (norm_nonneg _) zero_le_one
    have h2 : ‖f m‖ * ‖g n‖ * (‖χ ((m * n : ℕ) : ZMod q)‖ *
          ‖(if m * n ≤ y then (1 : ℂ) else 0) -
            perronMean (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2)) (1 / Real.log (x : ℝ)) ((x : ℝ) ^ 2)‖)
        ≤ ‖f m‖ * ‖g n‖ * (1 * c) :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    calc ‖f m * g n * χ ((m * n : ℕ) : ZMod q) *
            ((if m * n ≤ y then (1 : ℂ) else 0) -
              perronMean (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2)) (1 / Real.log (x : ℝ)) ((x : ℝ) ^ 2))‖
        = ‖f m‖ * ‖g n‖ * ‖χ ((m * n : ℕ) : ZMod q)‖ *
            ‖(if m * n ≤ y then (1 : ℂ) else 0) -
              perronMean (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2)) (1 / Real.log (x : ℝ)) ((x : ℝ) ^ 2)‖ := by
          rw [norm_mul, norm_mul, norm_mul]
      _ = ‖f m‖ * ‖g n‖ * (‖χ ((m * n : ℕ) : ZMod q)‖ *
            ‖(if m * n ≤ y then (1 : ℂ) else 0) -
              perronMean (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2)) (1 / Real.log (x : ℝ)) ((x : ℝ) ^ 2)‖) := by
          ring
      _ ≤ ‖f m‖ * ‖g n‖ * (1 * c) := h2
      _ = ‖f m‖ * ‖g n‖ * c := by ring
  calc ‖∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
        f m * g n * χ ((m * n : ℕ) : ZMod q) *
          ((if m * n ≤ y then (1 : ℂ) else 0) -
            perronMean (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2)) (1 / Real.log (x : ℝ)) ((x : ℝ) ^ 2))‖
      ≤ ∑ m ∈ Finset.Icc 1 M, ‖∑ n ∈ Finset.Icc 1 N,
          f m * g n * χ ((m * n : ℕ) : ZMod q) *
            ((if m * n ≤ y then (1 : ℂ) else 0) -
              perronMean (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2)) (1 / Real.log (x : ℝ)) ((x : ℝ) ^ 2))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
          ‖f m * g n * χ ((m * n : ℕ) : ZMod q) *
            ((if m * n ≤ y then (1 : ℂ) else 0) -
              perronMean (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2)) (1 / Real.log (x : ℝ)) ((x : ℝ) ^ 2))‖ := by
        apply Finset.sum_le_sum
        intro m _
        exact norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N, ‖f m‖ * ‖g n‖ * c := by
        apply Finset.sum_le_sum
        intro m hm
        apply Finset.sum_le_sum
        intro n hn
        exact hterm m hm n hn
    _ = c * (∑ m ∈ Finset.Icc 1 M, ‖f m‖) * (∑ n ∈ Finset.Icc 1 N, ‖g n‖) := by
        calc ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N, ‖f m‖ * ‖g n‖ * c
            = ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N, (c * ‖f m‖) * ‖g n‖ := by
              apply Finset.sum_congr rfl
              intro m _
              apply Finset.sum_congr rfl
              intro n _
              ring
          _ = (∑ m ∈ Finset.Icc 1 M, c * ‖f m‖) * (∑ n ∈ Finset.Icc 1 N, ‖g n‖) := by
              rw [← Finset.sum_mul_sum]
          _ = (c * ∑ m ∈ Finset.Icc 1 M, ‖f m‖) * (∑ n ∈ Finset.Icc 1 N, ‖g n‖) := by
              rw [← Finset.mul_sum]
          _ = c * (∑ m ∈ Finset.Icc 1 M, ‖f m‖) * (∑ n ∈ Finset.Icc 1 N, ‖g n‖) := by
              ring

/-- **The truncated-sum bound at a fixed `y`** — the assembly of the fixed
arrangement's opening moves at one truncation point: rearrangement, per-pair
split, triangle inequality, the sum–integral interchange for the main term
and the explicit error bound for the remainder. This is the per-`y` content
of equation (26.12), exact. -/
theorem typeII_truncated_le (q M N x y : ℕ) (hx : 2 ≤ x) (hyx : y ≤ x)
    (f g : ℕ → ℂ) (χ : DirichletCharacter ℂ q)
    (hf : ∀ m : ℕ, m ∉ Finset.Icc 1 M → f m = 0)
    (hg : ∀ n : ℕ, n ∉ Finset.Icc 1 N → g n = 0) :
    ‖∑ n' ∈ Finset.range (y + 1), dirichletConvC f g n' * χ (n' : ZMod q)‖
      ≤ ‖(∫ t in (-((x : ℝ) ^ 2))..((x : ℝ) ^ 2),
            twistedF q M (1 / Real.log (x : ℝ)) t f χ *
              twistedG q N (1 / Real.log (x : ℝ)) t g χ *
              (Complex.exp ((((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I) *
                  (Real.log ((y : ℝ) + 1/2) : ℂ)) /
                (((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I))) / (2 * Real.pi)‖ +
        (8 * Real.exp 2 * ((y : ℝ) + 1/2) / (x : ℝ) ^ 2) *
          (∑ m ∈ Finset.Icc 1 M, ‖f m‖) * (∑ n ∈ Finset.Icc 1 N, ‖g n‖) := by
  have hrearr := convC_truncated_eq_double_sum q y M N f g χ hf hg
  rw [hrearr]
  have hsplit : ∀ m ∈ Finset.Icc 1 M, ∀ n ∈ Finset.Icc 1 N,
      f m * g n * χ ((m * n : ℕ) : ZMod q) * (if m * n ≤ y then (1 : ℂ) else 0)
        = f m * g n * χ ((m * n : ℕ) : ZMod q) *
            perronMean (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2)) (1 / Real.log (x : ℝ)) ((x : ℝ) ^ 2) +
          f m * g n * χ ((m * n : ℕ) : ZMod q) *
            ((if m * n ≤ y then (1 : ℂ) else 0) -
              perronMean (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2)) (1 / Real.log (x : ℝ)) ((x : ℝ) ^ 2)) := by
    intro m _ n _
    ring
  calc ‖∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
        f m * g n * χ ((m * n : ℕ) : ZMod q) * (if m * n ≤ y then (1 : ℂ) else 0)‖
      = ‖∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
          (f m * g n * χ ((m * n : ℕ) : ZMod q) *
              perronMean (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2)) (1 / Real.log (x : ℝ)) ((x : ℝ) ^ 2) +
            f m * g n * χ ((m * n : ℕ) : ZMod q) *
              ((if m * n ≤ y then (1 : ℂ) else 0) -
                perronMean (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2)) (1 / Real.log (x : ℝ)) ((x : ℝ) ^ 2)))‖ := by
        congr 1
        apply Finset.sum_congr rfl
        intro m hm
        apply Finset.sum_congr rfl
        intro n hn
        exact hsplit m hm n hn
    _ = ‖(∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
            f m * g n * χ ((m * n : ℕ) : ZMod q) *
              perronMean (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2)) (1 / Real.log (x : ℝ)) ((x : ℝ) ^ 2)) +
          (∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
            f m * g n * χ ((m * n : ℕ) : ZMod q) *
              ((if m * n ≤ y then (1 : ℂ) else 0) -
                perronMean (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2)) (1 / Real.log (x : ℝ)) ((x : ℝ) ^ 2)))‖ := by
        congr 1
        exact (Finset.sum_congr rfl (fun m _ => Finset.sum_add_distrib)).trans Finset.sum_add_distrib
    _ ≤ ‖∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
            f m * g n * χ ((m * n : ℕ) : ZMod q) *
              perronMean (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2)) (1 / Real.log (x : ℝ)) ((x : ℝ) ^ 2)‖ +
        ‖∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
            f m * g n * χ ((m * n : ℕ) : ZMod q) *
              ((if m * n ≤ y then (1 : ℂ) else 0) -
                perronMean (((m * n : ℕ) : ℝ) / ((y : ℝ) + 1/2)) (1 / Real.log (x : ℝ)) ((x : ℝ) ^ 2))‖ :=
        norm_add_le _ _
    _ ≤ ‖(∫ t in (-((x : ℝ) ^ 2))..((x : ℝ) ^ 2),
            twistedF q M (1 / Real.log (x : ℝ)) t f χ *
              twistedG q N (1 / Real.log (x : ℝ)) t g χ *
              (Complex.exp ((((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I) *
                  (Real.log ((y : ℝ) + 1/2) : ℂ)) /
                (((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I))) / (2 * Real.pi)‖ +
        (8 * Real.exp 2 * ((y : ℝ) + 1/2) / (x : ℝ) ^ 2) *
          (∑ m ∈ Finset.Icc 1 M, ‖f m‖) * (∑ n ∈ Finset.Icc 1 N, ‖g n‖) := by
        apply add_le_add
        · exact le_of_eq (congrArg (fun z => ‖z‖) (mainTerm_eq_integral q M N x y hx f g χ))
        · exact expansion_error_norm_le q M N x y hx hyx f g χ

end ErrorSumAssembly

section MeanSquareAssembly

/-- **The path denominator dominates the max** — `max(α, |t|) ≤ |α + it|`,
the pointwise fact behind the `|α + it| ≍ max{α, |t|}` of the fixed
arrangement's step 6. -/
theorem path_norm_ge_max (α t : ℝ) (hα : 0 < α) :
    max α |t| ≤ ‖(α : ℂ) + t * Complex.I‖ := by
  have h1 : α ≤ ‖(α : ℂ) + t * Complex.I‖ := perron_vertical_norm_ge α t hα
  have h2 : |t| ≤ ‖(α : ℂ) + t * Complex.I‖ := by
    have him : ((α : ℂ) + t * Complex.I).im = t := by
      simp [Complex.add_im, Complex.mul_im]
    have h := Complex.abs_im_le_norm ((α : ℂ) + t * Complex.I)
    rw [him] at h
    exact h
  exact max_le h1 h2

/-- **The integrand-norm factorization, pointwise in `t`** — the norm of the
twisted-sum product times the `Y`-factor splits exactly, with the
exponential numerator contributing `exp(α·log Y)`. -/
theorem twisted_factor_norm_eq (q M N y : ℕ) (f g : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) (α0 t : ℝ) :
    ‖twistedF q M α0 t f χ * twistedG q N α0 t g χ *
        (Complex.exp (((α0 : ℂ) + t * Complex.I) * (Real.log ((y : ℝ) + 1/2) : ℂ)) /
          ((α0 : ℂ) + t * Complex.I))‖
      = ‖twistedF q M α0 t f χ‖ * ‖twistedG q N α0 t g χ‖ *
          (Real.exp (α0 * Real.log ((y : ℝ) + 1/2)) / ‖(α0 : ℂ) + t * Complex.I‖) := by
  have hre : (((α0 : ℂ) + t * Complex.I) * (Real.log ((y : ℝ) + 1/2) : ℂ)).re
      = α0 * Real.log ((y : ℝ) + 1/2) := by
    simp [Complex.mul_re, Complex.add_re, Complex.add_im]
  rw [norm_mul, norm_mul, norm_div, Complex.norm_exp, hre]

/-- **The division-by-`2π` norm**, exact for the positive real divisor. -/
theorem norm_div_two_pi (z : ℂ) : ‖z / (2 * Real.pi)‖ = ‖z‖ / (2 * Real.pi) := by
  rw [norm_div]
  congr 1
  have h2pi : (2 : ℂ) * (Real.pi : ℂ) = (((2 * Real.pi : ℝ)) : ℂ) := by push_cast; ring
  rw [h2pi]
  exact (RCLike.norm_ofReal (K := ℂ) (2 * Real.pi)).trans (abs_of_pos (by positivity))

/-- **The truncated-sum bound in integral-of-norm form** — the per-`(q, χ, y)`
chain: the (26.12) expansion, the norm of the integral majorized by the
integral of the norm, and the pointwise factorization. This is the raw input
to the mean-square assembly, before the `y`-independence discharge. -/
theorem truncated_le_norm_integral (q M N x y : ℕ) (hx : 2 ≤ x) (hyx : y ≤ x)
    (f g : ℕ → ℂ) (χ : DirichletCharacter ℂ q)
    (hf : ∀ m : ℕ, m ∉ Finset.Icc 1 M → f m = 0)
    (hg : ∀ n : ℕ, n ∉ Finset.Icc 1 N → g n = 0) :
    ‖∑ n' ∈ Finset.range (y + 1), dirichletConvC f g n' * χ (n' : ZMod q)‖
      ≤ (∫ t in (-((x : ℝ) ^ 2))..((x : ℝ) ^ 2),
          ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
            ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ *
            (Real.exp ((1 / Real.log (x : ℝ)) * Real.log ((y : ℝ) + 1/2)) /
              ‖(((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I)‖)) / (2 * Real.pi) +
        (8 * Real.exp 2 * ((y : ℝ) + 1/2) / (x : ℝ) ^ 2) *
          (∑ m ∈ Finset.Icc 1 M, ‖f m‖) * (∑ n ∈ Finset.Icc 1 N, ‖g n‖) := by
  have h0 := typeII_truncated_le q M N x y hx hyx f g χ hf hg
  have hxpos : (0 : ℝ) < (x : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    positivity
  have hab : -((x : ℝ) ^ 2) ≤ (x : ℝ) ^ 2 := by linarith [sq_nonneg (x : ℝ)]
  -- the norm-of-integral majorization
  have hnormint : ‖∫ t in (-((x : ℝ) ^ 2))..((x : ℝ) ^ 2),
        twistedF q M (1 / Real.log (x : ℝ)) t f χ *
          twistedG q N (1 / Real.log (x : ℝ)) t g χ *
          (Complex.exp ((((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I) *
              (Real.log ((y : ℝ) + 1/2) : ℂ)) /
            (((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I))‖
      ≤ ∫ t in (-((x : ℝ) ^ 2))..((x : ℝ) ^ 2),
        ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ *
          twistedG q N (1 / Real.log (x : ℝ)) t g χ *
          (Complex.exp ((((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I) *
              (Real.log ((y : ℝ) + 1/2) : ℂ)) /
            (((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I))‖ :=
    intervalIntegral.norm_integral_le_integral_norm hab
  -- the pointwise factorization rewrites the norm integral
  have hfact : ∫ t in (-((x : ℝ) ^ 2))..((x : ℝ) ^ 2),
        ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ *
          twistedG q N (1 / Real.log (x : ℝ)) t g χ *
          (Complex.exp ((((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I) *
              (Real.log ((y : ℝ) + 1/2) : ℂ)) /
            (((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I))‖
      = ∫ t in (-((x : ℝ) ^ 2))..((x : ℝ) ^ 2),
        ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
          ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ *
          (Real.exp ((1 / Real.log (x : ℝ)) * Real.log ((y : ℝ) + 1/2)) /
            ‖(((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I)‖) := by
    apply intervalIntegral.integral_congr
    intro t _
    exact twisted_factor_norm_eq q M N y f g χ (1 / Real.log (x : ℝ)) t
  -- assemble: the divisor norm, the majorization, the congruence
  have hdiv := norm_div_two_pi (∫ t in (-((x : ℝ) ^ 2))..((x : ℝ) ^ 2),
    twistedF q M (1 / Real.log (x : ℝ)) t f χ *
      twistedG q N (1 / Real.log (x : ℝ)) t g χ *
      (Complex.exp ((((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I) *
          (Real.log ((y : ℝ) + 1/2) : ℂ)) /
        (((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I)))
  have hpipos : (0 : ℝ) < 2 * Real.pi := by positivity
  calc ‖∑ n' ∈ Finset.range (y + 1), dirichletConvC f g n' * χ (n' : ZMod q)‖
      ≤ ‖(∫ t in (-((x : ℝ) ^ 2))..((x : ℝ) ^ 2),
            twistedF q M (1 / Real.log (x : ℝ)) t f χ *
              twistedG q N (1 / Real.log (x : ℝ)) t g χ *
              (Complex.exp ((((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I) *
                  (Real.log ((y : ℝ) + 1/2) : ℂ)) /
                (((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I))) / (2 * Real.pi)‖ +
          (8 * Real.exp 2 * ((y : ℝ) + 1/2) / (x : ℝ) ^ 2) *
            (∑ m ∈ Finset.Icc 1 M, ‖f m‖) * (∑ n ∈ Finset.Icc 1 N, ‖g n‖) := h0
    _ ≤ (∫ t in (-((x : ℝ) ^ 2))..((x : ℝ) ^ 2),
          ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
            ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ *
            (Real.exp ((1 / Real.log (x : ℝ)) * Real.log ((y : ℝ) + 1/2)) /
              ‖(((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I)‖)) / (2 * Real.pi) +
          (8 * Real.exp 2 * ((y : ℝ) + 1/2) / (x : ℝ) ^ 2) *
            (∑ m ∈ Finset.Icc 1 M, ‖f m‖) * (∑ n ∈ Finset.Icc 1 N, ‖g n‖) := by
        have hstep : ‖(∫ t in (-((x : ℝ) ^ 2))..((x : ℝ) ^ 2),
              twistedF q M (1 / Real.log (x : ℝ)) t f χ *
                twistedG q N (1 / Real.log (x : ℝ)) t g χ *
                (Complex.exp ((((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I) *
                    (Real.log ((y : ℝ) + 1/2) : ℂ)) /
                  (((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I))) / (2 * Real.pi)‖
            ≤ (∫ t in (-((x : ℝ) ^ 2))..((x : ℝ) ^ 2),
              ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
                ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ *
                (Real.exp ((1 / Real.log (x : ℝ)) * Real.log ((y : ℝ) + 1/2)) /
                  ‖(((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I)‖)) / (2 * Real.pi) := by
          rw [hdiv]
          apply (div_le_div_iff_of_pos_right hpipos).mpr
          exact hnormint.trans_eq hfact
        exact add_le_add hstep le_rfl

end MeanSquareAssembly

section YIndependence

/-- **The half-integer dominance** — `x + 1/2 ≤ x²` for `x ≥ 2`, the
elementary input of the uniform exponential bound. -/
theorem half_add_le_sq (x : ℝ) (hx : 2 ≤ x) : x + 1/2 ≤ x^2 := by nlinarith

/-- **The uniform exponential bound** — `exp((1/log x)·log(y + 1/2)) ≤ e²`
for `y ≤ x`, the `y`-independence input of the fixed arrangement's step 6:
since `y + 1/2 ≤ x²`, the exponent is at most `(1/log x)·2·log x = 2`. -/
theorem exp_logY_le_exp_two (x y : ℕ) (hx : 2 ≤ x) (hyx : y ≤ x) :
    Real.exp ((1 / Real.log (x : ℝ)) * Real.log ((y : ℝ) + 1/2)) ≤ Real.exp 2 := by
  have hxR : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hxlog : (0 : ℝ) < Real.log (x : ℝ) := Real.log_pos (by linarith)
  have hyR : (y : ℝ) ≤ (x : ℝ) := by exact_mod_cast hyx
  have h1 : (y : ℝ) + 1/2 ≤ (x : ℝ) + 1/2 := by linarith
  have h2 : (x : ℝ) + 1/2 ≤ (x : ℝ) ^ 2 := half_add_le_sq (x : ℝ) hxR
  have h3 : (y : ℝ) + 1/2 ≤ (x : ℝ) ^ 2 := h1.trans h2
  have hpos : (0 : ℝ) < (y : ℝ) + 1/2 := by
    have hym : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg y
    linarith
  have hlog : Real.log ((y : ℝ) + 1/2) ≤ 2 * Real.log (x : ℝ) := by
    have h4 : Real.log ((y : ℝ) + 1/2) ≤ Real.log ((x : ℝ) ^ 2) :=
      Real.log_le_log hpos h3
    have h5 : Real.log ((x : ℝ) ^ 2) = 2 * Real.log (x : ℝ) := by
      rw [Real.log_pow]
      ring
    rw [h5] at h4
    exact h4
  apply Real.exp_le_exp.mpr
  calc (1 / Real.log (x : ℝ)) * Real.log ((y : ℝ) + 1/2)
      ≤ (1 / Real.log (x : ℝ)) * (2 * Real.log (x : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = 2 := by field_simp

/-- **Continuity of the twist factor in the real parameter** — the
exponential of a continuous affine composite. -/
theorem twistExp_continuous (α0 : ℝ) (m : ℕ) :
    Continuous fun t : ℝ => twistExp α0 t m := by
  unfold twistExp
  fun_prop

/-- **Continuity of the twisted sums in the real parameter** — finite sums
of continuous twists. -/
theorem twistedF_continuous (q M : ℕ) (α0 : ℝ) (f : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) :
    Continuous fun t : ℝ => twistedF q M α0 t f χ := by
  unfold twistedF
  apply continuous_finsetSum
  intro m hm
  exact continuous_const.mul (twistExp_continuous α0 m)

theorem twistedG_continuous (q N : ℕ) (α0 : ℝ) (g : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) :
    Continuous fun t : ℝ => twistedG q N α0 t g χ := by
  unfold twistedG
  apply continuous_finsetSum
  intro n hn
  exact continuous_const.mul (twistExp_continuous α0 n)

/-- **The pointwise integrand bound with the max-denominator** — the
arrangement's `1/|α + it| ≤ 1/max{α, |t|}` composed with the exponential
bound, pointwise in `t`. -/
theorem integrand_norm_le_max_form (q M N x y : ℕ) (hx : 2 ≤ x) (hyx : y ≤ x)
    (f g : ℕ → ℂ) (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
        ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ *
        (Real.exp ((1 / Real.log (x : ℝ)) * Real.log ((y : ℝ) + 1/2)) /
          ‖(((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I)‖)
      ≤ ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
        ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ *
        (Real.exp 2 / max (1 / Real.log (x : ℝ)) |t|) := by
  have hxR : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hxlog : (0 : ℝ) < Real.log (x : ℝ) := Real.log_pos (by linarith)
  have hα : (0 : ℝ) < 1 / Real.log (x : ℝ) := by positivity
  have hE := exp_logY_le_exp_two x y hx hyx
  have hmaxle := path_norm_ge_max (1 / Real.log (x : ℝ)) t hα
  have hmaxpos : (0 : ℝ) < max (1 / Real.log (x : ℝ)) |t| :=
    lt_of_lt_of_le hα (le_max_left _ _)
  have hpathpos : (0 : ℝ) < ‖(((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I)‖ :=
    lt_of_lt_of_le hmaxpos hmaxle
  have he2nn : (0 : ℝ) ≤ Real.exp 2 := by positivity
  have step1 : Real.exp ((1 / Real.log (x : ℝ)) * Real.log ((y : ℝ) + 1/2)) /
        ‖(((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I)‖
      ≤ Real.exp 2 / ‖(((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I)‖ :=
    (div_le_div_iff_of_pos_right hpathpos).mpr hE
  have step2 : Real.exp 2 / ‖(((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I)‖
      ≤ Real.exp 2 / max (1 / Real.log (x : ℝ)) |t| :=
    div_le_div_of_nonneg_left he2nn hmaxpos hmaxle
  have step12 := step1.trans step2
  exact mul_le_mul_of_nonneg_left step12
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- **The uniform-in-`y` truncated bound** — the arrangement's step 6
discharge: after the exponential and denominator bounds, nothing on the
right depends on `y` any more. -/
theorem truncated_le_uniform (q M N x y : ℕ) (hx : 2 ≤ x) (hyx : y ≤ x)
    (f g : ℕ → ℂ) (χ : DirichletCharacter ℂ q)
    (hf : ∀ m : ℕ, m ∉ Finset.Icc 1 M → f m = 0)
    (hg : ∀ n : ℕ, n ∉ Finset.Icc 1 N → g n = 0) :
    ‖∑ n' ∈ Finset.range (y + 1), dirichletConvC f g n' * χ (n' : ZMod q)‖
      ≤ (Real.exp 2 / (2 * Real.pi)) *
          (∫ t in (-((x : ℝ) ^ 2))..((x : ℝ) ^ 2),
            ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
              ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ /
              max (1 / Real.log (x : ℝ)) |t|) +
        (8 * Real.exp 2 * ((x : ℝ) + 1/2) / (x : ℝ) ^ 2) *
          (∑ m ∈ Finset.Icc 1 M, ‖f m‖) * (∑ n ∈ Finset.Icc 1 N, ‖g n‖) := by
  have hxR : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hyR : (y : ℝ) ≤ (x : ℝ) := by exact_mod_cast hyx
  have hxlog : (0 : ℝ) < Real.log (x : ℝ) := Real.log_pos (by linarith)
  have hα : (0 : ℝ) < 1 / Real.log (x : ℝ) := by positivity
  have h0 := truncated_le_norm_integral q M N x y hx hyx f g χ hf hg
  have hab : -((x : ℝ) ^ 2) ≤ (x : ℝ) ^ 2 := by
    have hxnn : (0 : ℝ) ≤ (x : ℝ) ^ 2 := sq_nonneg _
    linarith
  -- continuity and integrability of both integrands
  have hmaxpos_t : ∀ t : ℝ, (0 : ℝ) < max (1 / Real.log (x : ℝ)) |t| :=
    fun t => lt_of_lt_of_le hα (le_max_left _ _)
  have hpathpos_t : ∀ t : ℝ, (0 : ℝ) < ‖(((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I)‖ :=
    fun t => lt_of_lt_of_le (hmaxpos_t t) (path_norm_ge_max _ t hα)
  have hFnorm : Continuous fun t : ℝ => ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ :=
    (twistedF_continuous q M _ f χ).norm
  have hGnorm : Continuous fun t : ℝ => ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ :=
    (twistedG_continuous q N _ g χ).norm
  have hpathnorm : Continuous fun t : ℝ => ‖(((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I)‖ := by
    have hpath : Continuous fun t : ℝ => (((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I) := by
      fun_prop
    exact hpath.norm
  have hint1 : IntervalIntegrable (fun t : ℝ =>
        ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
          ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ *
          (Real.exp ((1 / Real.log (x : ℝ)) * Real.log ((y : ℝ) + 1/2)) /
            ‖(((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I)‖))
      MeasureTheory.volume (-((x : ℝ) ^ 2)) ((x : ℝ) ^ 2) := by
    apply Continuous.intervalIntegrable
    exact (hFnorm.mul hGnorm).mul (continuous_const.div hpathnorm (fun t =>
      ne_of_gt (hpathpos_t t)))
  have hint2 : IntervalIntegrable (fun t : ℝ =>
        ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
          ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ *
          (Real.exp 2 / max (1 / Real.log (x : ℝ)) |t|))
      MeasureTheory.volume (-((x : ℝ) ^ 2)) ((x : ℝ) ^ 2) := by
    apply Continuous.intervalIntegrable
    have hmaxcont : Continuous fun t : ℝ => max (1 / Real.log (x : ℝ)) |t| := by
      fun_prop
    exact (hFnorm.mul hGnorm).mul (continuous_const.div hmaxcont (fun t =>
      ne_of_gt (hmaxpos_t t)))
  -- the integral comparison
  have hcmp : (∫ t in (-((x : ℝ) ^ 2))..((x : ℝ) ^ 2),
        ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
          ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ *
          (Real.exp ((1 / Real.log (x : ℝ)) * Real.log ((y : ℝ) + 1/2)) /
            ‖(((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I)‖))
      ≤ ∫ t in (-((x : ℝ) ^ 2))..((x : ℝ) ^ 2),
        ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
          ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ *
          (Real.exp 2 / max (1 / Real.log (x : ℝ)) |t|) :=
    intervalIntegral.integral_mono_on hab hint1 hint2 (fun t _ =>
      integrand_norm_le_max_form q M N x y hx hyx f g χ t)
  -- the max-form integral equals e2 times the bare integral, pointwise algebra
  have hrewrite : ∫ t in (-((x : ℝ) ^ 2))..((x : ℝ) ^ 2),
        ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
          ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ *
          (Real.exp 2 / max (1 / Real.log (x : ℝ)) |t|)
      = Real.exp 2 * ∫ t in (-((x : ℝ) ^ 2))..((x : ℝ) ^ 2),
        ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
          ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ /
          max (1 / Real.log (x : ℝ)) |t| := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  -- the error monotonicity in y
  have hypos : (0 : ℝ) < (y : ℝ) + 1/2 := by
    have hym : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg y
    linarith
  have hxhalf : (0 : ℝ) < (x : ℝ) ^ 2 := by positivity
  have herr : (8 * Real.exp 2 * ((y : ℝ) + 1/2) / (x : ℝ) ^ 2) *
        (∑ m ∈ Finset.Icc 1 M, ‖f m‖) * (∑ n ∈ Finset.Icc 1 N, ‖g n‖)
      ≤ (8 * Real.exp 2 * ((x : ℝ) + 1/2) / (x : ℝ) ^ 2) *
        (∑ m ∈ Finset.Icc 1 M, ‖f m‖) * (∑ n ∈ Finset.Icc 1 N, ‖g n‖) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply (div_le_div_iff_of_pos_right hxhalf).mpr
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  -- assembly
  calc ‖∑ n' ∈ Finset.range (y + 1), dirichletConvC f g n' * χ (n' : ZMod q)‖
      ≤ (∫ t in (-((x : ℝ) ^ 2))..((x : ℝ) ^ 2),
          ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
            ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ *
            (Real.exp ((1 / Real.log (x : ℝ)) * Real.log ((y : ℝ) + 1/2)) /
              ‖(((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I)‖)) / (2 * Real.pi) +
          (8 * Real.exp 2 * ((y : ℝ) + 1/2) / (x : ℝ) ^ 2) *
            (∑ m ∈ Finset.Icc 1 M, ‖f m‖) * (∑ n ∈ Finset.Icc 1 N, ‖g n‖) := h0
    _ ≤ (Real.exp 2 * ∫ t in (-((x : ℝ) ^ 2))..((x : ℝ) ^ 2),
          ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
            ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ /
            max (1 / Real.log (x : ℝ)) |t|) / (2 * Real.pi) +
          (8 * Real.exp 2 * ((x : ℝ) + 1/2) / (x : ℝ) ^ 2) *
            (∑ m ∈ Finset.Icc 1 M, ‖f m‖) * (∑ n ∈ Finset.Icc 1 N, ‖g n‖) := by
        have hdivle : (∫ t in (-((x : ℝ) ^ 2))..((x : ℝ) ^ 2),
              ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
                ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ *
                (Real.exp ((1 / Real.log (x : ℝ)) * Real.log ((y : ℝ) + 1/2)) /
                  ‖(((1 / Real.log (x : ℝ)) : ℝ) + t * Complex.I)‖)) / (2 * Real.pi)
            ≤ (Real.exp 2 * ∫ t in (-((x : ℝ) ^ 2))..((x : ℝ) ^ 2),
              ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
                ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ /
                max (1 / Real.log (x : ℝ)) |t|) / (2 * Real.pi) := by
          rw [← hrewrite]
          apply (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * Real.pi)).mpr
          exact hcmp
        exact add_le_add hdivle herr
    _ = (Real.exp 2 / (2 * Real.pi)) *
          (∫ t in (-((x : ℝ) ^ 2))..((x : ℝ) ^ 2),
            ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
              ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ /
              max (1 / Real.log (x : ℝ)) |t|) +
          (8 * Real.exp 2 * ((x : ℝ) + 1/2) / (x : ℝ) ^ 2) *
            (∑ m ∈ Finset.Icc 1 M, ‖f m‖) * (∑ n ∈ Finset.Icc 1 N, ‖g n‖) := by
        ring

/-- **The maximum discharge** — the uniform bound applies at every
truncation point, so it applies to their maximum. This is the exact point
where the maximum over `y` leaves the estimate. -/
theorem maxTruncated_le_uniform (q M N x : ℕ) (hx : 2 ≤ x)
    (f g : ℕ → ℂ) (χ : DirichletCharacter ℂ q)
    (hf : ∀ m : ℕ, m ∉ Finset.Icc 1 M → f m = 0)
    (hg : ∀ n : ℕ, n ∉ Finset.Icc 1 N → g n = 0) :
    maxTruncatedCharSum q x (dirichletConvC f g) χ
      ≤ (Real.exp 2 / (2 * Real.pi)) *
          (∫ t in (-((x : ℝ) ^ 2))..((x : ℝ) ^ 2),
            ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
              ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ /
              max (1 / Real.log (x : ℝ)) |t|) +
        (8 * Real.exp 2 * ((x : ℝ) + 1/2) / (x : ℝ) ^ 2) *
          (∑ m ∈ Finset.Icc 1 M, ‖f m‖) * (∑ n ∈ Finset.Icc 1 N, ‖g n‖) := by
  unfold maxTruncatedCharSum
  apply Finset.sup'_le
  intro y hy
  have hyx : y ≤ x := by
    have : y < x + 1 := Finset.mem_range.mp hy
    omega
  exact truncated_le_uniform q M N x y hx hyx f g χ hf hg

end YIndependence




end


-- The primitive-character filters below need classical decidability; the
-- instance declared inside the original `noncomputable section` does not
-- reach past its closing `end`, so it is re-declared here, still file-local.
attribute [local instance] Classical.propDecidable

section ErrorControl

/-- **Cauchy–Schwarz for the first moment of a finite sequence** — step 5 of
the fixed arrangement, generic form: the ℓ¹ sum is at most `√card` times the
ℓ² norm, by `Finset.sum_mul_sq_le_sq_mul_sq` against the constant-one
sequence. -/
theorem sum_norm_le_sqrt_card_mul_sqrt (s : Finset ℕ) (f : ℕ → ℂ) :
    (∑ m ∈ s, ‖f m‖) ≤
      Real.sqrt (s.card : ℝ) * Real.sqrt (∑ m ∈ s, ‖f m‖ ^ 2) := by
  have hcs : (∑ m ∈ s, (1 : ℝ) * ‖f m‖) ^ 2 ≤
      (∑ m ∈ s, (1 : ℝ) ^ 2) * ∑ m ∈ s, ‖f m‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => 1) (fun m => ‖f m‖)
  have hs1 : (∑ m ∈ s, (1 : ℝ) * ‖f m‖) = ∑ m ∈ s, ‖f m‖ := by
    apply Finset.sum_congr rfl
    intro m _
    ring
  have hcard : (∑ m ∈ s, (1 : ℝ) ^ 2) = (s.card : ℝ) := by simp
  rw [hs1, hcard] at hcs
  have hsnn : (0 : ℝ) ≤ ∑ m ∈ s, ‖f m‖ :=
    Finset.sum_nonneg fun m _ => norm_nonneg _
  have key := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq hsnn, Real.sqrt_mul (Nat.cast_nonneg (s.card))] at key
  exact key

/-- **The specialized first-moment bound on `[1, M]`** — the card is exactly
`M`. -/
theorem sum_norm_icc_le (M : ℕ) (f : ℕ → ℂ) :
    (∑ m ∈ Finset.Icc 1 M, ‖f m‖) ≤
      Real.sqrt (M : ℝ) * Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖ ^ 2) := by
  have h := sum_norm_le_sqrt_card_mul_sqrt (Finset.Icc 1 M) f
  have hcard : (Finset.Icc 1 M).card = M := by
    rw [Nat.card_Icc]
    omega
  rw [hcard] at h
  exact h

/-- **The per-pair expansion error bounded by the ℓ² norms** — the
arrangement's `O(‖f‖₂‖g‖₂)` shape before the support bookkeeping: the
first-moment factors are absorbed by Cauchy–Schwarz, with the square roots
of the support endpoints factored out. -/
theorem expansion_error_le_l2 (M N x y : ℕ) (f g : ℕ → ℂ) :
    (8 * Real.exp 2 * ((y : ℝ) + 1/2) / (x : ℝ) ^ 2) *
        (∑ m ∈ Finset.Icc 1 M, ‖f m‖) * (∑ n ∈ Finset.Icc 1 N, ‖g n‖)
      ≤ (8 * Real.exp 2 * ((y : ℝ) + 1/2) / (x : ℝ) ^ 2) *
        (Real.sqrt (M : ℝ) * Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖ ^ 2)) *
        (Real.sqrt (N : ℝ) * Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖ ^ 2)) := by
  have hf := sum_norm_icc_le M f
  have hg := sum_norm_icc_le N g
  have hCnn : (0 : ℝ) ≤ 8 * Real.exp 2 * ((y : ℝ) + 1/2) / (x : ℝ) ^ 2 := by positivity
  have h1 := mul_le_mul hf hg (Finset.sum_nonneg fun n _ => norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  calc (8 * Real.exp 2 * ((y : ℝ) + 1/2) / (x : ℝ) ^ 2) *
        (∑ m ∈ Finset.Icc 1 M, ‖f m‖) * (∑ n ∈ Finset.Icc 1 N, ‖g n‖)
      = (8 * Real.exp 2 * ((y : ℝ) + 1/2) / (x : ℝ) ^ 2) *
        ((∑ m ∈ Finset.Icc 1 M, ‖f m‖) * (∑ n ∈ Finset.Icc 1 N, ‖g n‖)) := by ring
    _ ≤ (8 * Real.exp 2 * ((y : ℝ) + 1/2) / (x : ℝ) ^ 2) *
        ((Real.sqrt (M : ℝ) * Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖ ^ 2)) *
        (Real.sqrt (N : ℝ) * Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left h1 hCnn
    _ = (8 * Real.exp 2 * ((y : ℝ) + 1/2) / (x : ℝ) ^ 2) *
        (Real.sqrt (M : ℝ) * Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖ ^ 2)) *
        (Real.sqrt (N : ℝ) * Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖ ^ 2)) := by ring

end ErrorControl

section SieveBridge

/-- **The window conversion** — `Ico 1 (1 + M)` as a finset of naturals is
exactly `Icc 1 M`, the bridge between the sieve's window shape and the
project's support intervals. -/
theorem ico_one_add_eq_icc (M : ℕ) : Finset.Ico 1 (1 + M) = Finset.Icc 1 M := by
  ext n
  simp only [Finset.mem_Ico, Finset.mem_Icc]
  omega

/-- **The twist norm, exact** — `‖m^{-(α+it)}‖ = exp(-α log m)`, an
application of WS1's `perron_norm_exp`. -/
theorem twistExp_norm (α t : ℝ) (m : ℕ) :
    ‖twistExp α t m‖ = Real.exp (-α * Real.log (m : ℝ)) := by
  unfold twistExp
  rw [perron_norm_exp]
  have hre : (((α : ℂ) + t * Complex.I).re) = α := by simp
  rw [hre]

/-- **The twist absorption** — `‖m^{-(α+it)}‖ ≤ 1` for `α ≥ 0`, the
machine-checked form of the arrangement's "the twist is just another
complex sequence of no larger ℓ² norm". For `m = 0` the logarithm is the
junk value `0` and the twist norm is exactly `1`; for `m ≥ 1` the exponent
is nonpositive. -/
theorem twistExp_norm_le_one (α t : ℝ) (m : ℕ) (hα : 0 ≤ α) :
    ‖twistExp α t m‖ ≤ 1 := by
  rw [twistExp_norm]
  have hlognn : (0 : ℝ) ≤ Real.log (m : ℝ) := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · rw [hm]
      simp
    · have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      exact Real.log_nonneg h1
  have hexp : -α * Real.log (m : ℝ) ≤ 0 := by
    have := mul_nonneg hα hlognn
    linarith
  calc Real.exp (-α * Real.log (m : ℝ)) ≤ Real.exp 0 := Real.exp_le_exp.mpr hexp
    _ = 1 := Real.exp_zero

/-- **The twisted sequence's pointwise ℓ² absorption** — `‖f(m)·twist‖² ≤
‖f(m)‖²`, uniformly in `t`. -/
theorem twisted_sq_norm_le (α t : ℝ) (hα : 0 ≤ α) (f : ℕ → ℂ) (m : ℕ) :
    ‖f m * twistExp α t m‖ ^ 2 ≤ ‖f m‖ ^ 2 := by
  rw [norm_mul, mul_pow]
  have h1 := twistExp_norm_le_one α t m hα
  have h2 : ‖twistExp α t m‖ ^ 2 ≤ 1 := by
    have hnn := norm_nonneg (twistExp α t m)
    nlinarith [h1]
  calc ‖f m‖ ^ 2 * ‖twistExp α t m‖ ^ 2
      ≤ ‖f m‖ ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖f m‖)
    _ = ‖f m‖ ^ 2 := mul_one _

/-- **The bridge** — the twisted sum `F_t(χ)` is exactly the sieve's
`characterSum` of the twisted sequence over the window `Ico 1 (1 + M)`:
termwise commutativity after the finset conversion. -/
theorem twistedF_eq_characterSum (q M : ℕ) (α t : ℝ) (f : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) :
    twistedF q M α t f χ =
      characterSum q 1 M (fun n => f n * twistExp α t n) χ := by
  unfold twistedF characterSum
  rw [← ico_one_add_eq_icc M]
  apply Finset.sum_congr rfl
  intro m _
  ring

/-- **Support of the twisted sequence** — it vanishes off the window
because the base sequence does. -/
theorem twisted_support (M : ℕ) (α t : ℝ) (f : ℕ → ℂ)
    (hsupp : ∀ m : ℕ, m ∉ Finset.Icc 1 M → f m = 0) :
    ∀ n : ℕ, n ∉ Finset.Ico 1 (1 + M) → f n * twistExp α t n = 0 := by
  intro n hn
  rw [ico_one_add_eq_icc M] at hn
  rw [hsupp n hn]
  simp

/-- **The second moment of the twisted sums** — the arrangement's first
sieve application, machine-checked: the weighted primitive-character second
moment of `F_t(χ)` is at most `(Q² + 2π⌊M/2⌋)` times the ℓ² mass of `f`,
uniformly in `t`. This is `characterLargeSieve_primary` applied to the
twisted sequence, the twist absorbed pointwise. -/
theorem twisted_second_moment (M Q : ℕ) (hM : 1 ≤ M) (hQ : 1 ≤ Q) (α t : ℝ)
    (hα : 0 ≤ α) (f : ℕ → ℂ)
    (hsupp : ∀ m : ℕ, m ∉ Finset.Icc 1 M → f m = 0) :
    ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          (fun χ => χ.IsPrimitive), ‖twistedF q M α t f χ‖ ^ 2
      ≤ ((Q : ℝ) ^ 2 + 2 * Real.pi * ((M / 2 : ℕ) : ℝ)) *
        ∑ m ∈ Finset.Icc 1 M, ‖f m‖ ^ 2 := by
  -- step 1: rewrite the twistedF sum as the characterSum sum
  have htransform :
      ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            (fun χ => χ.IsPrimitive), ‖twistedF q M α t f χ‖ ^ 2
        = ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            (fun χ => χ.IsPrimitive),
            ‖characterSum q 1 M (fun n => f n * twistExp α t n) χ‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro q _
    congr 1
    apply Finset.sum_congr rfl
    intro χ _
    rw [twistedF_eq_characterSum q M α t f χ]
  rw [htransform]
  -- step 2: the sieve applied to the twisted sequence
  have hsieve := characterLargeSieve_primary M Q 1 hM hQ
    (fun n => f n * twistExp α t n) (twisted_support M α t f hsupp)
  -- step 3: twist absorption on the coefficient mass
  have habsorb : ∑ n ∈ Finset.Ico 1 (1 + M), ‖f n * twistExp α t n‖ ^ 2
      ≤ ∑ m ∈ Finset.Icc 1 M, ‖f m‖ ^ 2 := by
    rw [← ico_one_add_eq_icc M]
    exact Finset.sum_le_sum fun m _ => twisted_sq_norm_le α t hα f m
  -- step 4: chain — the sieve's mass factor is nonnegative
  have hmassnn : (0 : ℝ) ≤ (Q : ℝ) ^ 2 + 2 * Real.pi * ((M / 2 : ℕ) : ℝ) := by positivity
  exact le_trans hsieve (mul_le_mul_of_nonneg_left habsorb hmassnn)

end SieveBridge

section FirstMoment

/-- **The weighted first moment becomes two second moments** — step 7 of the
fixed arrangement, machine-checked: for each fixed `t`, Cauchy–Schwarz over
the sigma finset of primitive characters, with the weight `q/φ(q)` split as
`√w·√w`. The two second-moment factors are exactly the objects bounded by
`twisted_second_moment`. -/
theorem twisted_first_moment_cs (M N Q : ℕ) (α t : ℝ) (f g : ℕ → ℂ) :
    ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          (fun χ => χ.IsPrimitive),
          ‖twistedF q M α t f χ‖ * ‖twistedG q N α t g χ‖
      ≤ Real.sqrt (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            (fun χ => χ.IsPrimitive), ‖twistedF q M α t f χ‖ ^ 2) *
        Real.sqrt (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            (fun χ => χ.IsPrimitive), ‖twistedG q N α t g χ‖ ^ 2) := by
  -- abbreviations for the pointwise quantities
  set w : ℕ → ℝ := fun q => (q : ℝ) / (Nat.totient q : ℝ) with hwdef
  -- step 1: distribute the weight inside the character sum, pointwise in q
  have hdist : ∀ q ∈ Finset.Icc 1 Q,
      w q * ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          (fun χ => χ.IsPrimitive),
          ‖twistedF q M α t f χ‖ * ‖twistedG q N α t g χ‖
        = ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          (fun χ => χ.IsPrimitive),
          w q * (‖twistedF q M α t f χ‖ * ‖twistedG q N α t g χ‖) := by
    intro q _
    rw [Finset.mul_sum]
  -- step 2: rewrite the double sum as a sigma sum
  have hsigma : ∑ q ∈ Finset.Icc 1 Q,
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          (fun χ => χ.IsPrimitive),
          w q * (‖twistedF q M α t f χ‖ * ‖twistedG q N α t g χ‖)
      = ∑ p ∈ (Finset.Icc 1 Q).sigma
          (fun q => (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            (fun χ => χ.IsPrimitive)),
          w p.1 * (‖twistedF p.1 M α t f p.2‖ * ‖twistedG p.1 N α t g p.2‖) := by
    rw [Finset.sum_sigma]
  -- step 3: pointwise split w·F·G = (√w·F)·(√w·G)
  have hsplit : ∀ p : (q : ℕ) × DirichletCharacter ℂ q,
      w p.1 * (‖twistedF p.1 M α t f p.2‖ * ‖twistedG p.1 N α t g p.2‖)
        = (Real.sqrt (w p.1) * ‖twistedF p.1 M α t f p.2‖) *
          (Real.sqrt (w p.1) * ‖twistedG p.1 N α t g p.2‖) := by
    intro p
    have hwnn : (0 : ℝ) ≤ w p.1 := by
      rw [hwdef]
      positivity
    have hwsqrt : Real.sqrt (w p.1) * Real.sqrt (w p.1) = w p.1 :=
      Real.mul_self_sqrt hwnn
    calc w p.1 * (‖twistedF p.1 M α t f p.2‖ * ‖twistedG p.1 N α t g p.2‖)
        = (Real.sqrt (w p.1) * Real.sqrt (w p.1)) *
          (‖twistedF p.1 M α t f p.2‖ * ‖twistedG p.1 N α t g p.2‖) := by
          rw [hwsqrt]
      _ = (Real.sqrt (w p.1) * ‖twistedF p.1 M α t f p.2‖) *
          (Real.sqrt (w p.1) * ‖twistedG p.1 N α t g p.2‖) := by ring
  -- step 4: Cauchy–Schwarz on the sigma finset
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    ((Finset.Icc 1 Q).sigma
      (fun q => (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
        (fun χ => χ.IsPrimitive)))
    (fun p => Real.sqrt (w p.1) * ‖twistedF p.1 M α t f p.2‖)
    (fun p => Real.sqrt (w p.1) * ‖twistedG p.1 N α t g p.2‖)
  -- step 5: the squared sums convert back to the weighted second moments
  have hsqF : ∑ p ∈ (Finset.Icc 1 Q).sigma
        (fun q => (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          (fun χ => χ.IsPrimitive)),
        (Real.sqrt (w p.1) * ‖twistedF p.1 M α t f p.2‖) ^ 2
      = ∑ q ∈ Finset.Icc 1 Q, w q *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          (fun χ => χ.IsPrimitive), ‖twistedF q M α t f χ‖ ^ 2 := by
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro χ _
    have hwnn : (0 : ℝ) ≤ w q := by
      rw [hwdef]
      positivity
    calc (Real.sqrt (w q) * ‖twistedF q M α t f χ‖) ^ 2
        = (Real.sqrt (w q)) ^ 2 * ‖twistedF q M α t f χ‖ ^ 2 := by ring
      _ = w q * ‖twistedF q M α t f χ‖ ^ 2 := by rw [Real.sq_sqrt hwnn]
  have hsqG : ∑ p ∈ (Finset.Icc 1 Q).sigma
        (fun q => (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          (fun χ => χ.IsPrimitive)),
        (Real.sqrt (w p.1) * ‖twistedG p.1 N α t g p.2‖) ^ 2
      = ∑ q ∈ Finset.Icc 1 Q, w q *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          (fun χ => χ.IsPrimitive), ‖twistedG q N α t g χ‖ ^ 2 := by
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro χ _
    have hwnn : (0 : ℝ) ≤ w q := by
      rw [hwdef]
      positivity
    calc (Real.sqrt (w q) * ‖twistedG q N α t g χ‖) ^ 2
        = (Real.sqrt (w q)) ^ 2 * ‖twistedG q N α t g χ‖ ^ 2 := by ring
      _ = w q * ‖twistedG q N α t g χ‖ ^ 2 := by rw [Real.sq_sqrt hwnn]
  -- step 6: assemble — the first sum rewritten through sigma is the CS input
  have hmain : ∑ q ∈ Finset.Icc 1 Q, w q *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          (fun χ => χ.IsPrimitive),
          ‖twistedF q M α t f χ‖ * ‖twistedG q N α t g χ‖
      = ∑ p ∈ (Finset.Icc 1 Q).sigma
          (fun q => (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            (fun χ => χ.IsPrimitive)),
          (Real.sqrt (w p.1) * ‖twistedF p.1 M α t f p.2‖) *
          (Real.sqrt (w p.1) * ‖twistedG p.1 N α t g p.2‖) := by
    calc ∑ q ∈ Finset.Icc 1 Q, w q *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            (fun χ => χ.IsPrimitive),
            ‖twistedF q M α t f χ‖ * ‖twistedG q N α t g χ‖
        = ∑ q ∈ Finset.Icc 1 Q,
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            (fun χ => χ.IsPrimitive),
            w q * (‖twistedF q M α t f χ‖ * ‖twistedG q N α t g χ‖) :=
          Finset.sum_congr rfl hdist
      _ = ∑ p ∈ (Finset.Icc 1 Q).sigma
            (fun q => (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
              (fun χ => χ.IsPrimitive)),
            w p.1 * (‖twistedF p.1 M α t f p.2‖ * ‖twistedG p.1 N α t g p.2‖) :=
          hsigma
      _ = ∑ p ∈ (Finset.Icc 1 Q).sigma
            (fun q => (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
              (fun χ => χ.IsPrimitive)),
            (Real.sqrt (w p.1) * ‖twistedF p.1 M α t f p.2‖) *
            (Real.sqrt (w p.1) * ‖twistedG p.1 N α t g p.2‖) :=
          Finset.sum_congr rfl fun p _ => hsplit p
  -- step 7: square-root both sides of Cauchy–Schwarz
  have hnn : (0 : ℝ) ≤ ∑ p ∈ (Finset.Icc 1 Q).sigma
        (fun q => (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          (fun χ => χ.IsPrimitive)),
        (Real.sqrt (w p.1) * ‖twistedF p.1 M α t f p.2‖) *
        (Real.sqrt (w p.1) * ‖twistedG p.1 N α t g p.2‖) :=
    Finset.sum_nonneg fun p _ => mul_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [hsqF, hsqG] at hcs
  have hsqrt := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq hnn] at hsqrt
  have hSFnn : (0 : ℝ) ≤ ∑ q ∈ Finset.Icc 1 Q, w q *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          (fun χ => χ.IsPrimitive), ‖twistedF q M α t f χ‖ ^ 2 :=
    Finset.sum_nonneg fun q _ => mul_nonneg (by
      rw [hwdef]; positivity) (Finset.sum_nonneg fun χ _ => sq_nonneg _)
  rw [Real.sqrt_mul hSFnn] at hsqrt
  rw [hmain]
  exact hsqrt

end FirstMoment

section FirstMomentAssembly

/-- **The per-t first moment bound, assembled** — step 7 of the fixed
arrangement complete: Cauchy–Schwarz followed by the two sieve
applications, one per twisted sequence. The bound is uniform in `t`, which
is what the `t`-integration consumes. -/
theorem twisted_first_moment_le (M N Q : ℕ) (hM : 1 ≤ M) (hN : 1 ≤ N) (hQ : 1 ≤ Q)
    (α t : ℝ) (hα : 0 ≤ α) (f g : ℕ → ℂ)
    (hsuppf : ∀ m : ℕ, m ∉ Finset.Icc 1 M → f m = 0)
    (hsuppg : ∀ n : ℕ, n ∉ Finset.Icc 1 N → g n = 0) :
    ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          (fun χ => χ.IsPrimitive),
          ‖twistedF q M α t f χ‖ * ‖twistedG q N α t g χ‖
      ≤ Real.sqrt (((Q : ℝ) ^ 2 + 2 * Real.pi * ((M / 2 : ℕ) : ℝ)) *
            ∑ m ∈ Finset.Icc 1 M, ‖f m‖ ^ 2) *
        Real.sqrt (((Q : ℝ) ^ 2 + 2 * Real.pi * ((N / 2 : ℕ) : ℝ)) *
            ∑ n ∈ Finset.Icc 1 N, ‖g n‖ ^ 2) := by
  have hcs := twisted_first_moment_cs M N Q α t f g
  have hsF := twisted_second_moment M Q hM hQ α t hα f hsuppf
  have hsG := twisted_second_moment N Q hN hQ α t hα g hsuppg
  -- monotonicity of the square root factors in the second moments
  have hsqrtF : Real.sqrt (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          (fun χ => χ.IsPrimitive), ‖twistedF q M α t f χ‖ ^ 2)
      ≤ Real.sqrt (((Q : ℝ) ^ 2 + 2 * Real.pi * ((M / 2 : ℕ) : ℝ)) *
        ∑ m ∈ Finset.Icc 1 M, ‖f m‖ ^ 2) :=
    Real.sqrt_le_sqrt hsF
  have hsqrtG : Real.sqrt (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          (fun χ => χ.IsPrimitive), ‖twistedG q N α t g χ‖ ^ 2)
      ≤ Real.sqrt (((Q : ℝ) ^ 2 + 2 * Real.pi * ((N / 2 : ℕ) : ℝ)) *
        ∑ n ∈ Finset.Icc 1 N, ‖g n‖ ^ 2) :=
    Real.sqrt_le_sqrt hsG
  exact le_trans hcs (mul_le_mul hsqrtF hsqrtG (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _))

end FirstMomentAssembly

section TIntegration

/-- **Interval integrability of the twisted integrand** — the pointwise
continuous quotient, denominator nonzero since `max (1/log x) |t|` is at
least `1/log x > 0`. Standalone so the interchange lemmas can consume it
per index. -/
theorem twisted_integrand_integrable (q M N x : ℕ) (hx : 2 ≤ x)
    (f g : ℕ → ℂ) (χ : DirichletCharacter ℂ q) :
    IntervalIntegrable (fun t : ℝ =>
        ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
          ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ /
          max (1 / Real.log (x : ℝ)) |t|)
      MeasureTheory.volume (-((x : ℝ) ^ 2)) ((x : ℝ) ^ 2) := by
  have hxR : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hxlog : (0 : ℝ) < Real.log (x : ℝ) := Real.log_pos (by linarith)
  have hα : (0 : ℝ) < 1 / Real.log (x : ℝ) := by positivity
  have hFnorm : Continuous fun t : ℝ => ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ :=
    (twistedF_continuous q M _ f χ).norm
  have hGnorm : Continuous fun t : ℝ => ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ :=
    (twistedG_continuous q N _ g χ).norm
  have hmaxcont : Continuous fun t : ℝ => max (1 / Real.log (x : ℝ)) |t| := by
    fun_prop
  have hmaxne : ∀ t : ℝ, max (1 / Real.log (x : ℝ)) |t| ≠ 0 :=
    fun t => ne_of_gt (lt_of_lt_of_le hα (le_max_left _ _))
  apply Continuous.intervalIntegrable
  exact (hFnorm.mul hGnorm).div hmaxcont hmaxne


/-- **The twisted-max integrand is continuous** — the denominator is
`max α |t| ≥ α > 0` everywhere. -/
theorem inv_max_continuous (α : ℝ) (hα : 0 < α) :
    Continuous fun t : ℝ => (max α |t|)⁻¹ := by
  have hmaxcont : Continuous fun t : ℝ => max α |t| := by fun_prop
  exact hmaxcont.inv₀ (fun t => ne_of_gt (lt_of_lt_of_le hα (le_max_left _ _)))

/-- **The t-integral of the arrangement's step 8** —
`∫_{-x²}^{x²} dt/max{α,|t|} ≤ 2 + 6 log x` for `α = 1/log x`, machine-checked
by piecewise FTC: the middle piece is exactly `2`, the flanks are each
`log x² - log α` by the logarithm FTC, the flank integrands identified
through the evenness of the integrand and `intervalIntegral.integral_comp_neg`. -/
theorem integral_inv_max_le (x : ℕ) (hx : 2 ≤ x) :
    ∫ t in (-((x : ℝ) ^ 2))..((x : ℝ) ^ 2), (max (1 / Real.log (x : ℝ)) |t|)⁻¹
      ≤ 2 + 6 * Real.log (x : ℝ) := by
  set α : ℝ := 1 / Real.log (x : ℝ) with hαdef
  set T : ℝ := (x : ℝ) ^ 2 with hTdef
  have hxR : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hxlog : (0 : ℝ) < Real.log (x : ℝ) := Real.log_pos (by linarith)
  have hα : (0 : ℝ) < α := by positivity
  have hT : (0 : ℝ) < T := by positivity
  have hαT : α ≤ T := by
    have h1 : 1 / Real.log (x : ℝ) ≤ 1 / Real.log 2 :=
      div_le_div_of_nonneg_left zero_le_one (Real.log_pos (by norm_num : (1:ℝ) < 2))
        (Real.log_le_log (by norm_num) hxR)
    have h2 : 1 / Real.log 2 ≤ 2 := by
      have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < Real.log 2)]
      nlinarith
    calc α ≤ 1 / Real.log 2 := h1
      _ ≤ 2 := h2
      _ ≤ T := by
        rw [hTdef]
        have : (2 : ℝ) ^ 2 ≤ (x : ℝ) ^ 2 := by nlinarith [hxR]
        nlinarith
  have hcont := inv_max_continuous α hα
  have hI : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ => (max α |t|)⁻¹)
      MeasureTheory.volume a b :=
    fun a b => hcont.intervalIntegrable a b
  -- the evenness of the integrand
  have heven : ∀ t : ℝ, (max α |(-t)|)⁻¹ = (max α |t|)⁻¹ := by
    intro t
    rw [abs_neg]
  -- the right piece, exact by FTC
  have hright : ∫ t in α..T, (max α |t|)⁻¹ = Real.log T - Real.log α := by
    have hcong : ∀ t ∈ Set.uIcc α T, (max α |t|)⁻¹ = t⁻¹ := by
      intro t ht
      have hmem : t ∈ Set.Icc α T := Set.uIcc_of_le hαT ▸ ht
      have htpos : α ≤ t := hmem.1
      have htnn : (0 : ℝ) ≤ t := lt_of_lt_of_le hα htpos |>.le
      have hmax : max α |t| = t := by
        rw [abs_of_nonneg htnn]
        exact max_eq_right htpos
      rw [hmax]
    rw [intervalIntegral.integral_congr hcong]
    have hderiv : ∀ t ∈ Set.uIcc α T, HasDerivAt Real.log t⁻¹ t := by
      intro t ht
      have hmem : t ∈ Set.Icc α T := Set.uIcc_of_le hαT ▸ ht
      exact Real.hasDerivAt_log (ne_of_gt (lt_of_lt_of_le hα hmem.1))
    have hint : IntervalIntegrable (fun t : ℝ => t⁻¹) MeasureTheory.volume α T := by
      apply ContinuousOn.intervalIntegrable
      apply continuousOn_inv₀.mono
      intro t ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      have hmem : t ∈ Set.Icc α T := Set.uIcc_of_le hαT ▸ ht
      exact ne_of_gt (lt_of_lt_of_le hα hmem.1)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  -- the left piece reduces to the right by evenness
  have hleft : ∫ t in (-T)..(-α), (max α |t|)⁻¹ = Real.log T - Real.log α := by
    calc ∫ t in (-T)..(-α), (max α |t|)⁻¹
        = ∫ t in (-T)..(-α), (fun u : ℝ => (max α |u|)⁻¹) (-t) := by
          apply intervalIntegral.integral_congr
          intro t _
          simp only [abs_neg]
      _ = ∫ t in α..T, (max α |t|)⁻¹ := by
          have h := intervalIntegral.integral_comp_neg
            (f := fun u : ℝ => (max α |u|)⁻¹) (a := -T) (b := -α)
          simp only [neg_neg] at h
          exact h
      _ = Real.log T - Real.log α := hright
  -- the middle piece, exact
  have hmid : ∫ t in (-α)..α, (max α |t|)⁻¹ = 2 := by
    have hcong : ∀ t ∈ Set.uIcc (-α) α, (max α |t|)⁻¹ = α⁻¹ := by
      intro t ht
      have hmem : t ∈ Set.Icc (-α) α := Set.uIcc_of_le (by linarith : -α ≤ α) ▸ ht
      have hle : |t| ≤ α := abs_le.mpr ⟨hmem.1, hmem.2⟩
      rw [max_eq_left hle]
    rw [intervalIntegral.integral_congr hcong, intervalIntegral.integral_const]
    have hne : α ≠ 0 := ne_of_gt hα
    rw [smul_eq_mul, show α - -α = 2 * α by ring, mul_assoc, mul_inv_cancel₀ hne, mul_one]
  -- the split
  have hsplit1 : ∫ t in (-T)..T, (max α |t|)⁻¹
      = (∫ t in (-T)..(-α), (max α |t|)⁻¹) + ∫ t in (-α)..T, (max α |t|)⁻¹ :=
    (intervalIntegral.integral_add_adjacent_intervals (hI _ _) (hI _ _)).symm
  have hsplit2 : ∫ t in (-α)..T, (max α |t|)⁻¹
      = (∫ t in (-α)..α, (max α |t|)⁻¹) + ∫ t in α..T, (max α |t|)⁻¹ :=
    (intervalIntegral.integral_add_adjacent_intervals (hI _ _) (hI _ _)).symm
  -- the logarithm arithmetic
  have hlogT : Real.log T = 2 * Real.log (x : ℝ) := by
    rw [hTdef, Real.log_pow]
    push_cast
    ring
  have hlogα : Real.log α = -Real.log (Real.log (x : ℝ)) := by
    rw [hαdef, one_div, Real.log_inv]
  have hloglog : Real.log (Real.log (x : ℝ)) ≤ Real.log (x : ℝ) := by
    have h := Real.log_le_sub_one_of_pos hxlog
    linarith
  -- assembly
  calc ∫ t in (-T)..T, (max α |t|)⁻¹
      = (∫ t in (-T)..(-α), (max α |t|)⁻¹) +
        ((∫ t in (-α)..α, (max α |t|)⁻¹) + ∫ t in α..T, (max α |t|)⁻¹) := by
        rw [hsplit1, hsplit2]
    _ = (Real.log T - Real.log α) + (2 + (Real.log T - Real.log α)) := by
        rw [hleft, hmid, hright]
    _ = 2 + 2 * (2 * Real.log (x : ℝ) + Real.log (Real.log (x : ℝ))) := by
        rw [hlogT, hlogα]
        ring
    _ ≤ 2 + 6 * Real.log (x : ℝ) := by
        nlinarith [hloglog, hxlog]

end TIntegration


section FinalAssembly
/-- sqrt of a sum is at most the sum of the sqrts. -/
theorem sqrt_add_le_add_sqrt_of_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_iff]
  constructor
  · exact add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
  · have key : (Real.sqrt a + Real.sqrt b) ^ 2
        = (Real.sqrt a)^2 + (Real.sqrt b)^2 + 2 * (Real.sqrt a * Real.sqrt b) := by ring
    rw [Real.sq_sqrt ha, Real.sq_sqrt hb] at key
    rw [key]
    have hnn : 0 ≤ Real.sqrt a * Real.sqrt b := mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
    linarith

/-- The number of primitive Dirichlet characters mod q is at most φ(q). -/
theorem primitive_char_card_le (q : ℕ) [NeZero q] :
    (((Finset.univ : Finset (DirichletCharacter ℂ q)).filter
      (fun χ => χ.IsPrimitive)).card : ℝ) ≤ (Nat.totient q : ℝ) := by
  have h1 : ((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive)).card
      ≤ (Finset.univ : Finset (DirichletCharacter ℂ q)).card := Finset.card_filter_le _ _
  have h2 : (Finset.univ : Finset (DirichletCharacter ℂ q)).card
      = Fintype.card (DirichletCharacter ℂ q) := Finset.card_univ
  have h3 : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  calc (((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive)).card : ℝ)
      ≤ ((Finset.univ : Finset (DirichletCharacter ℂ q)).card : ℝ) := by exact_mod_cast h1
    _ = (q.totient : ℝ) := by rw [h2, h3]

/-- twice the floor of M/2 is at most M, as reals. -/
theorem two_mul_cast_div_two_le (M : ℕ) : 2 * ((M / 2 : ℕ) : ℝ) ≤ (M : ℝ) := by
  have h := Nat.div_mul_le_self M 2
  have h2 : ((M / 2 : ℕ) : ℝ) * 2 ≤ (M : ℝ) := by exact_mod_cast h
  linarith

/-- the truncated ℓ² sum over the truncated support is at most the original over [1,M]. -/
theorem sum_norm_sq_trunc_mono (x M : ℕ) (f : ℕ → ℂ) :
    ∑ m ∈ Finset.Icc 1 (min M x), ‖truncAt x f m‖ ^ 2
      ≤ ∑ m ∈ Finset.Icc 1 M, ‖f m‖ ^ 2 := by
  have step1 : ∑ m ∈ Finset.Icc 1 (min M x), ‖truncAt x f m‖ ^ 2
      ≤ ∑ m ∈ Finset.Icc 1 (min M x), ‖f m‖ ^ 2 :=
    sum_norm_sq_truncAt_le x (min M x) f
  have step2 : ∑ m ∈ Finset.Icc 1 (min M x), ‖f m‖ ^ 2
      ≤ ∑ m ∈ Finset.Icc 1 M, ‖f m‖ ^ 2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.Icc_subset_Icc_right (min_le_left M x)
    · intro i _ _
      exact sq_nonneg _
  exact step1.trans step2

/-- the logarithmic integral factor absorbed: 2 + 6 log x ≤ 9 log x for x ≥ 2. -/
theorem two_add_six_log_le_nine_log (x : ℕ) (hx : 2 ≤ x) :
    2 + 6 * Real.log (x : ℝ) ≤ 9 * Real.log (x : ℝ) := by
  have hxR : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlogx : Real.log 2 ≤ Real.log (x : ℝ) := Real.log_le_log (by norm_num) hxR
  nlinarith

/-- sqrt pi ≤ pi since pi ≥ 1. -/
theorem sqrt_pi_le_pi : Real.sqrt Real.pi ≤ Real.pi := by
  rw [Real.sqrt_le_iff]
  constructor
  · exact le_of_lt Real.pi_pos
  · nlinarith [Real.pi_gt_three]

/-- The key expansion: sqrt((Q²+πM)(Q²+πN)) ≤ π·(√(MN) + Q√M + Q√N + Q²). -/
theorem sqrt_sieve_factor_le (M N Q : ℕ) :
    Real.sqrt (((Q:ℝ)^2 + Real.pi * M) * ((Q:ℝ)^2 + Real.pi * N))
      ≤ Real.pi * (Real.sqrt ((M:ℝ) * N) + (Q:ℝ) * Real.sqrt M +
          (Q:ℝ) * Real.sqrt N + (Q:ℝ)^2) := by
  have hQnn : (0:ℝ) ≤ (Q:ℝ) := Nat.cast_nonneg Q
  have hMnn : (0:ℝ) ≤ (M:ℝ) := Nat.cast_nonneg M
  have hNnn : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
  have hpinn : (0:ℝ) ≤ Real.pi := le_of_lt Real.pi_pos
  -- expand the product
  have hexpand : ((Q:ℝ)^2 + Real.pi * M) * ((Q:ℝ)^2 + Real.pi * N)
      = (Q:ℝ)^4 + Real.pi * (Q:ℝ)^2 * M + Real.pi * (Q:ℝ)^2 * N + Real.pi^2 * (M * N) := by ring
  -- the four square-root evaluations
  have e1 : Real.sqrt ((Q:ℝ)^4) = (Q:ℝ)^2 := by
    have : (Q:ℝ)^4 = ((Q:ℝ)^2)^2 := by ring
    rw [this, Real.sqrt_sq (sq_nonneg _)]
  have e2 : Real.sqrt (Real.pi * (Q:ℝ)^2 * M) = Real.sqrt Real.pi * (Q:ℝ) * Real.sqrt M := by
    have h1 : Real.pi * (Q:ℝ)^2 * (M:ℝ) = (Real.sqrt Real.pi * (Q:ℝ) * Real.sqrt M)^2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hpinn, Real.sq_sqrt hMnn]
    rw [h1, Real.sqrt_sq (by positivity)]
  have e3 : Real.sqrt (Real.pi * (Q:ℝ)^2 * N) = Real.sqrt Real.pi * (Q:ℝ) * Real.sqrt N := by
    have h1 : Real.pi * (Q:ℝ)^2 * (N:ℝ) = (Real.sqrt Real.pi * (Q:ℝ) * Real.sqrt N)^2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hpinn, Real.sq_sqrt hNnn]
    rw [h1, Real.sqrt_sq (by positivity)]
  have e4 : Real.sqrt (Real.pi^2 * ((M:ℝ) * N)) = Real.pi * Real.sqrt ((M:ℝ) * N) := by
    have h1 : Real.pi^2 * ((M:ℝ) * N) = (Real.pi * Real.sqrt ((M:ℝ) * N))^2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hMnn hNnn)]
    rw [h1, Real.sqrt_sq (by positivity)]
  -- nonneg pieces for the iterated add lemma
  have nn1 : (0:ℝ) ≤ (Q:ℝ)^4 := by positivity
  have nn2 : (0:ℝ) ≤ Real.pi * (Q:ℝ)^2 * M := by positivity
  have nn3 : (0:ℝ) ≤ Real.pi * (Q:ℝ)^2 * N := by positivity
  have nn4 : (0:ℝ) ≤ Real.pi^2 * ((M:ℝ) * N) := by positivity
  -- iterate sqrt-add
  have hadd := sqrt_add_le_add_sqrt_of_nonneg ((Q:ℝ)^4 + Real.pi * (Q:ℝ)^2 * M + Real.pi * (Q:ℝ)^2 * N)
    (Real.pi^2 * ((M:ℝ) * N)) (by positivity) nn4
  have hadd2 := sqrt_add_le_add_sqrt_of_nonneg ((Q:ℝ)^4 + Real.pi * (Q:ℝ)^2 * M)
    (Real.pi * (Q:ℝ)^2 * N) (by positivity) nn3
  have hadd3 := sqrt_add_le_add_sqrt_of_nonneg ((Q:ℝ)^4) (Real.pi * (Q:ℝ)^2 * M) nn1 nn2
  -- coefficient comparisons
  have c1 : (Q:ℝ)^2 ≤ Real.pi * (Q:ℝ)^2 := by
    have : (1:ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    nlinarith [sq_nonneg (Q:ℝ)]
  have c2 : Real.sqrt Real.pi * (Q:ℝ) * Real.sqrt M ≤ Real.pi * (Q:ℝ) * Real.sqrt M := by
    have h := mul_le_mul_of_nonneg_right sqrt_pi_le_pi (mul_nonneg hQnn (Real.sqrt_nonneg (M:ℝ)))
    calc Real.sqrt Real.pi * (Q:ℝ) * Real.sqrt M
        = Real.sqrt Real.pi * ((Q:ℝ) * Real.sqrt M) := by ring
      _ ≤ Real.pi * ((Q:ℝ) * Real.sqrt M) := h
      _ = Real.pi * (Q:ℝ) * Real.sqrt M := by ring
  have c3 : Real.sqrt Real.pi * (Q:ℝ) * Real.sqrt N ≤ Real.pi * (Q:ℝ) * Real.sqrt N := by
    have h := mul_le_mul_of_nonneg_right sqrt_pi_le_pi (mul_nonneg hQnn (Real.sqrt_nonneg (N:ℝ)))
    calc Real.sqrt Real.pi * (Q:ℝ) * Real.sqrt N
        = Real.sqrt Real.pi * ((Q:ℝ) * Real.sqrt N) := by ring
      _ ≤ Real.pi * ((Q:ℝ) * Real.sqrt N) := h
      _ = Real.pi * (Q:ℝ) * Real.sqrt N := by ring
  calc Real.sqrt (((Q:ℝ)^2 + Real.pi * M) * ((Q:ℝ)^2 + Real.pi * N))
      = Real.sqrt ((Q:ℝ)^4 + Real.pi * (Q:ℝ)^2 * M + Real.pi * (Q:ℝ)^2 * N + Real.pi^2 * (M * N)) := by
        rw [hexpand]
    _ ≤ Real.sqrt ((Q:ℝ)^4) + Real.sqrt (Real.pi * (Q:ℝ)^2 * M) +
          Real.sqrt (Real.pi * (Q:ℝ)^2 * N) + Real.sqrt (Real.pi^2 * (M * N)) := by
        have s1 := hadd
        have s2 := add_le_add_right hadd2 (Real.sqrt (Real.pi^2 * (M * N)))
        have s3 := add_le_add_right hadd3 (Real.sqrt (Real.pi * (Q:ℝ)^2 * N) + Real.sqrt (Real.pi^2 * (M * N)))
        linarith [s1, s2, s3]
    _ = (Q:ℝ)^2 + Real.sqrt Real.pi * (Q:ℝ) * Real.sqrt M +
          Real.sqrt Real.pi * (Q:ℝ) * Real.sqrt N + Real.pi * Real.sqrt ((M:ℝ) * N) := by
        rw [e1, e2, e3, e4]
    _ ≤ Real.pi * (Q:ℝ)^2 + Real.pi * (Q:ℝ) * Real.sqrt M +
          Real.pi * (Q:ℝ) * Real.sqrt N + Real.pi * Real.sqrt ((M:ℝ) * N) := by
        linarith [c1, c2, c3]
    _ = Real.pi * (Real.sqrt ((M:ℝ) * N) + (Q:ℝ) * Real.sqrt M +
          (Q:ℝ) * Real.sqrt N + (Q:ℝ)^2) := by ring

/-- **The error-sum bound** — the Perron expansion error summed over the
weighted primitive characters, after Cauchy–Schwarz converts the first
moments and the truncated lengths are absorbed by √(M'N') ≤ x. -/
theorem typeII_error_sum_le (M' N' x Q : ℕ) (hx : 2 ≤ x) (hM'x : M' ≤ x) (hN'x : N' ≤ x)
    (f g : ℕ → ℂ) :
    ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          (fun χ => χ.IsPrimitive),
          (8 * Real.exp 2 * ((x : ℝ) + 1/2) / (x : ℝ)^2) *
            (∑ m ∈ Finset.Icc 1 M', ‖f m‖) * (∑ n ∈ Finset.Icc 1 N', ‖g n‖)
      ≤ 10 * Real.exp 2 * (Q : ℝ)^2 *
          Real.sqrt (∑ m ∈ Finset.Icc 1 M', ‖f m‖^2) *
          Real.sqrt (∑ n ∈ Finset.Icc 1 N', ‖g n‖^2) := by
  have hxR : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
  set L1f : ℝ := ∑ m ∈ Finset.Icc 1 M', ‖f m‖ with hL1f
  set L1g : ℝ := ∑ n ∈ Finset.Icc 1 N', ‖g n‖ with hL1g
  set Sf : ℝ := ∑ m ∈ Finset.Icc 1 M', ‖f m‖^2 with hSf
  set Sg : ℝ := ∑ n ∈ Finset.Icc 1 N', ‖g n‖^2 with hSg
  set E : ℝ := (8 * Real.exp 2 * ((x : ℝ) + 1/2) / (x : ℝ)^2) * L1f * L1g with hEdef
  have hL1fnn : (0 : ℝ) ≤ L1f := Finset.sum_nonneg fun m _ => norm_nonneg _
  have hL1gnn : (0 : ℝ) ≤ L1g := Finset.sum_nonneg fun n _ => norm_nonneg _
  have hEnn : (0 : ℝ) ≤ E := by
    rw [hEdef]
    positivity
  -- per-q comparison: the inner sum is #prim copies of E, and #prim ≤ φ(q)
  have hperq : ∀ q ∈ Finset.Icc 1 Q,
      ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            (fun χ => χ.IsPrimitive), E
        ≤ (q : ℝ) * E := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqpos : 0 < q := hq1
    haveI : NeZero q := ⟨by omega⟩
    have hsum : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          (fun χ => χ.IsPrimitive), E
        = (((Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            (fun χ => χ.IsPrimitive)).card : ℝ) * E := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    have hcard := primitive_char_card_le q
    have hφpos : (0 : ℝ) < (Nat.totient q : ℝ) := by
      have h1 := Nat.totient_pos.mpr hqpos
      exact_mod_cast h1
    have hwnn : (0 : ℝ) ≤ (q : ℝ)/(Nat.totient q : ℝ) := by positivity
    calc ((q : ℝ) / (Nat.totient q : ℝ)) *
          ((((Finset.univ : Finset (DirichletCharacter ℂ q)).filter
              (fun χ => χ.IsPrimitive)).card : ℝ) * E)
        ≤ ((q : ℝ) / (Nat.totient q : ℝ)) * ((Nat.totient q : ℝ) * E) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hEnn) hwnn
      _ = (q : ℝ) * E := by
          field_simp
  -- sum of q over Icc 1 Q is at most Q²
  have hsumq : ∑ q ∈ Finset.Icc 1 Q, (q : ℝ) ≤ (Q : ℝ)^2 := by
    calc ∑ q ∈ Finset.Icc 1 Q, (q : ℝ)
        ≤ ∑ q ∈ Finset.Icc 1 Q, (Q : ℝ) := by
          apply Finset.sum_le_sum
          intro q hq
          have h1 := (Finset.mem_Icc.mp hq).2
          exact_mod_cast h1
      _ = (Q : ℝ) * (Q : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : (Finset.Icc 1 Q).card = Q := by
            rw [Nat.card_Icc]
            omega
          rw [hcard]
      _ = (Q : ℝ)^2 := by ring
  -- the core error estimate: E ≤ 10e²·√Sf·√Sg
  have hsqrtM'x : Real.sqrt (M' : ℝ) ≤ Real.sqrt (x : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hM'x)
  have hsqrtN'x : Real.sqrt (N' : ℝ) ≤ Real.sqrt (x : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hN'x)
  have hsqrtMN : Real.sqrt (M' : ℝ) * Real.sqrt (N' : ℝ) ≤ (x : ℝ) := by
    calc Real.sqrt (M' : ℝ) * Real.sqrt (N' : ℝ)
        ≤ Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) :=
          mul_le_mul hsqrtM'x hsqrtN'x (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = (x : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg x)
  have hcsf := sum_norm_icc_le M' f
  have hcsg := sum_norm_icc_le N' g
  have hprodfac : L1f * L1g ≤ (x : ℝ) * (Real.sqrt Sf * Real.sqrt Sg) := by
    have h1 : L1f * L1g ≤ (Real.sqrt (M' : ℝ) * Real.sqrt Sf) * (Real.sqrt (N' : ℝ) * Real.sqrt Sg) :=
      mul_le_mul hcsf hcsg hL1gnn (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    calc L1f * L1g
        ≤ (Real.sqrt (M' : ℝ) * Real.sqrt Sf) * (Real.sqrt (N' : ℝ) * Real.sqrt Sg) := h1
      _ = (Real.sqrt (M' : ℝ) * Real.sqrt (N' : ℝ)) * (Real.sqrt Sf * Real.sqrt Sg) := by ring
      _ ≤ (x : ℝ) * (Real.sqrt Sf * Real.sqrt Sg) :=
          mul_le_mul_of_nonneg_right hsqrtMN (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hKnn : (0 : ℝ) ≤ Real.sqrt Sf * Real.sqrt Sg :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hcoefnn : (0 : ℝ) ≤ 8 * Real.exp 2 * ((x : ℝ) + 1/2) / (x : ℝ)^2 := by positivity
  have hhalf : ((x : ℝ) + 1/2) / (x : ℝ) ≤ 5/4 := by
    rw [div_le_iff₀ hxpos]
    nlinarith [hxR]
  have hEbound : E ≤ 10 * Real.exp 2 * (Real.sqrt Sf * Real.sqrt Sg) := by
    have hstep1 : E ≤ (8 * Real.exp 2 * ((x : ℝ) + 1/2) / (x : ℝ)^2) *
        ((x : ℝ) * (Real.sqrt Sf * Real.sqrt Sg)) := by
      rw [hEdef, mul_assoc]
      exact mul_le_mul_of_nonneg_left hprodfac hcoefnn
    have hstep2 : (8 * Real.exp 2 * ((x : ℝ) + 1/2) / (x : ℝ)^2) *
          ((x : ℝ) * (Real.sqrt Sf * Real.sqrt Sg))
        = (8 * Real.exp 2 * (((x : ℝ) + 1/2) / (x : ℝ))) * (Real.sqrt Sf * Real.sqrt Sg) := by
      field_simp
    have hstep3 : (8 * Real.exp 2 * (((x : ℝ) + 1/2) / (x : ℝ))) * (Real.sqrt Sf * Real.sqrt Sg)
        ≤ (8 * Real.exp 2 * (5/4)) * (Real.sqrt Sf * Real.sqrt Sg) := by
      apply mul_le_mul_of_nonneg_right _ hKnn
      apply mul_le_mul_of_nonneg_left hhalf
      positivity
    calc E ≤ (8 * Real.exp 2 * ((x : ℝ) + 1/2) / (x : ℝ)^2) *
            ((x : ℝ) * (Real.sqrt Sf * Real.sqrt Sg)) := hstep1
      _ = (8 * Real.exp 2 * (((x : ℝ) + 1/2) / (x : ℝ))) * (Real.sqrt Sf * Real.sqrt Sg) := hstep2
      _ ≤ (8 * Real.exp 2 * (5/4)) * (Real.sqrt Sf * Real.sqrt Sg) := hstep3
      _ = 10 * Real.exp 2 * (Real.sqrt Sf * Real.sqrt Sg) := by ring
  -- assemble
  calc ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          (fun χ => χ.IsPrimitive),
          (8 * Real.exp 2 * ((x : ℝ) + 1/2) / (x : ℝ)^2) *
            (∑ m ∈ Finset.Icc 1 M', ‖f m‖) * (∑ n ∈ Finset.Icc 1 N', ‖g n‖)
      = ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          (fun χ => χ.IsPrimitive), E := rfl
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, (q : ℝ) * E :=
        Finset.sum_le_sum hperq
    _ = (∑ q ∈ Finset.Icc 1 Q, (q : ℝ)) * E := by
        rw [Finset.sum_mul]
    _ ≤ (Q : ℝ)^2 * E :=
        mul_le_mul_of_nonneg_right hsumq hEnn
    _ ≤ (Q : ℝ)^2 * (10 * Real.exp 2 * (Real.sqrt Sf * Real.sqrt Sg)) :=
        mul_le_mul_of_nonneg_left hEbound (sq_nonneg _)
    _ = 10 * Real.exp 2 * (Q : ℝ)^2 *
          Real.sqrt (∑ m ∈ Finset.Icc 1 M', ‖f m‖^2) *
          Real.sqrt (∑ n ∈ Finset.Icc 1 N', ‖g n‖^2) := by ring

/-- **The main-term interchange bound** — the weighted primitive-character
sum of the Perron main integrals, with the finite `(q,χ)`-sum moved inside
the `t`-integral, bounded pointwise by the twisted first moment and then
integrated against `∫ dt/max{α,|t|} ≤ 2 + 6 log x`. -/
theorem typeII_main_sum_le (M N x Q : ℕ) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hx : 2 ≤ x) (hQ : 1 ≤ Q) (f g : ℕ → ℂ)
    (hsuppf : ∀ m : ℕ, m ∉ Finset.Icc 1 M → f m = 0)
    (hsuppg : ∀ n : ℕ, n ∉ Finset.Icc 1 N → g n = 0) :
    ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          (fun χ => χ.IsPrimitive),
          (Real.exp 2 / (2 * Real.pi)) *
            (∫ t in (-((x : ℝ)^2))..((x : ℝ)^2),
              ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
                ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ /
                max (1 / Real.log (x : ℝ)) |t|)
      ≤ (Real.exp 2 / (2 * Real.pi)) * (2 + 6 * Real.log (x : ℝ)) *
          Real.sqrt (((Q : ℝ)^2 + 2 * Real.pi * ((M / 2 : ℕ) : ℝ)) *
            ∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
          Real.sqrt (((Q : ℝ)^2 + 2 * Real.pi * ((N / 2 : ℕ) : ℝ)) *
            ∑ n ∈ Finset.Icc 1 N, ‖g n‖^2) := by
  have hxR : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hxlog : (0 : ℝ) < Real.log (x : ℝ) := Real.log_pos (by linarith)
  have hαnn : (0 : ℝ) ≤ 1 / Real.log (x : ℝ) := by positivity
  have hc0nn : (0 : ℝ) ≤ Real.exp 2 / (2 * Real.pi) := by positivity
  have hB0nn : (0 : ℝ) ≤ Real.sqrt (((Q : ℝ)^2 + 2 * Real.pi * ((M / 2 : ℕ) : ℝ)) *
        ∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
      Real.sqrt (((Q : ℝ)^2 + 2 * Real.pi * ((N / 2 : ℕ) : ℝ)) *
        ∑ n ∈ Finset.Icc 1 N, ‖g n‖^2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  -- per-q integrability of the weighted inner character sum
  have hintq : ∀ q ∈ Finset.Icc 1 Q,
      IntervalIntegrable (fun t : ℝ => ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            (fun χ => χ.IsPrimitive),
            ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
              ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ /
              max (1 / Real.log (x : ℝ)) |t|)
        MeasureTheory.volume (-((x : ℝ)^2)) ((x : ℝ)^2) := by
    intro q hq
    have hinner : IntervalIntegrable (fun t : ℝ =>
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            (fun χ => χ.IsPrimitive),
            ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
              ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ /
              max (1 / Real.log (x : ℝ)) |t|)
        MeasureTheory.volume (-((x : ℝ)^2)) ((x : ℝ)^2) := by
      have hsum := IntervalIntegrable.sum
        ((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive))
        (fun χ _ => twisted_integrand_integrable q M N x hx f g χ)
      have heq : (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            (fun χ => χ.IsPrimitive), fun t : ℝ =>
            ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
              ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ /
              max (1 / Real.log (x : ℝ)) |t|)
          = (fun t : ℝ =>
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
              (fun χ => χ.IsPrimitive),
              ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
                ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ /
                max (1 / Real.log (x : ℝ)) |t|) := by
        funext t
        rw [Finset.sum_apply]
      rw [← heq]
      exact hsum
    exact hinner.const_mul ((q : ℝ) / (Nat.totient q : ℝ))
  -- integrability of the full pointwise weighted sum
  have hinttotal : IntervalIntegrable (fun t : ℝ =>
        ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            (fun χ => χ.IsPrimitive),
            ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
              ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ /
              max (1 / Real.log (x : ℝ)) |t|)
      MeasureTheory.volume (-((x : ℝ)^2)) ((x : ℝ)^2) := by
    have hsum := IntervalIntegrable.sum (Finset.Icc 1 Q) (fun q hq => hintq q hq)
    have heq : (∑ q ∈ Finset.Icc 1 Q, fun t : ℝ => ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            (fun χ => χ.IsPrimitive),
            ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
              ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ /
              max (1 / Real.log (x : ℝ)) |t|)
        = (fun t : ℝ =>
          ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
              (fun χ => χ.IsPrimitive),
              ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
                ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ /
                max (1 / Real.log (x : ℝ)) |t|) := by
      funext t
      rw [Finset.sum_apply]
    rw [← heq]
    exact hsum
  -- per-q: move the character sum inside the t-integral
  have step1 : ∀ q ∈ Finset.Icc 1 Q,
      ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            (fun χ => χ.IsPrimitive),
            (∫ t in (-((x : ℝ)^2))..((x : ℝ)^2),
              ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
                ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ /
                max (1 / Real.log (x : ℝ)) |t|)
        = ∫ t in (-((x : ℝ)^2))..((x : ℝ)^2), ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            (fun χ => χ.IsPrimitive),
            ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
              ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ /
              max (1 / Real.log (x : ℝ)) |t| := by
    intro q hq
    calc ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            (fun χ => χ.IsPrimitive),
            (∫ t in (-((x : ℝ)^2))..((x : ℝ)^2),
              ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
                ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ /
                max (1 / Real.log (x : ℝ)) |t|)
        = ((q : ℝ) / (Nat.totient q : ℝ)) *
          (∫ t in (-((x : ℝ)^2))..((x : ℝ)^2),
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
              (fun χ => χ.IsPrimitive),
              ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
                ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ /
                max (1 / Real.log (x : ℝ)) |t|) := by
          congr 1
          exact (intervalIntegral.integral_finsetSum
            (f := fun χ => fun t : ℝ =>
              ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
                ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ /
                max (1 / Real.log (x : ℝ)) |t|)
            (fun χ _ => twisted_integrand_integrable q M N x hx f g χ)).symm
      _ = ∫ t in (-((x : ℝ)^2))..((x : ℝ)^2), ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            (fun χ => χ.IsPrimitive),
            ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
              ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ /
              max (1 / Real.log (x : ℝ)) |t| :=
          (intervalIntegral.integral_const_mul _ _).symm
  -- the full interchange
  have hrewrite : (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          (fun χ => χ.IsPrimitive),
          (∫ t in (-((x : ℝ)^2))..((x : ℝ)^2),
            ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
              ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ /
              max (1 / Real.log (x : ℝ)) |t|))
      = ∫ t in (-((x : ℝ)^2))..((x : ℝ)^2),
        ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            (fun χ => χ.IsPrimitive),
            ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
              ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ /
              max (1 / Real.log (x : ℝ)) |t| := by
    calc (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            (fun χ => χ.IsPrimitive),
            (∫ t in (-((x : ℝ)^2))..((x : ℝ)^2),
              ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
                ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ /
                max (1 / Real.log (x : ℝ)) |t|))
        = ∑ q ∈ Finset.Icc 1 Q, (∫ t in (-((x : ℝ)^2))..((x : ℝ)^2),
            ((q : ℝ) / (Nat.totient q : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
              (fun χ => χ.IsPrimitive),
              ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
                ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ /
                max (1 / Real.log (x : ℝ)) |t|) :=
          Finset.sum_congr rfl step1
      _ = ∫ t in (-((x : ℝ)^2))..((x : ℝ)^2),
          ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
              (fun χ => χ.IsPrimitive),
              ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
                ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ /
                max (1 / Real.log (x : ℝ)) |t| :=
          (intervalIntegral.integral_finsetSum
            (f := fun q : ℕ => fun t : ℝ => ((q : ℝ) / (Nat.totient q : ℝ)) *
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
                (fun χ => χ.IsPrimitive),
                ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
                  ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ /
                  max (1 / Real.log (x : ℝ)) |t|)
            (fun q hq => hintq q hq)).symm
  -- the pointwise bound: factor 1/max out of the finite sum, then the
  -- twisted first moment
  have hpoint : ∀ t : ℝ, t ∈ Set.Icc (-((x : ℝ)^2)) ((x : ℝ)^2) →
      (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            (fun χ => χ.IsPrimitive),
            ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
              ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ /
              max (1 / Real.log (x : ℝ)) |t|)
        ≤ (Real.sqrt (((Q : ℝ)^2 + 2 * Real.pi * ((M / 2 : ℕ) : ℝ)) *
              ∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
            Real.sqrt (((Q : ℝ)^2 + 2 * Real.pi * ((N / 2 : ℕ) : ℝ)) *
              ∑ n ∈ Finset.Icc 1 N, ‖g n‖^2)) *
          (max (1 / Real.log (x : ℝ)) |t|)⁻¹ := by
    intro t _ht
    have hmnormnn : (0 : ℝ) ≤ (max (1 / Real.log (x : ℝ)) |t|)⁻¹ :=
      inv_nonneg.mpr (le_trans hαnn (le_max_left _ _))
    have hfm := twisted_first_moment_le M N Q hM hN hQ
      (1 / Real.log (x : ℝ)) t hαnn f g hsuppf hsuppg
    -- per-q factoring of the common inverse
    have h1 : ∀ q ∈ Finset.Icc 1 Q,
        ((q : ℝ) / (Nat.totient q : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
              (fun χ => χ.IsPrimitive),
              ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
                ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ /
                max (1 / Real.log (x : ℝ)) |t|
          = (max (1 / Real.log (x : ℝ)) |t|)⁻¹ *
            (((q : ℝ) / (Nat.totient q : ℝ)) *
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
                (fun χ => χ.IsPrimitive),
                ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
                  ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖) := by
      intro q hq
      calc ((q : ℝ) / (Nat.totient q : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
              (fun χ => χ.IsPrimitive),
              ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
                ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ /
                max (1 / Real.log (x : ℝ)) |t|
          = ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
              (fun χ => χ.IsPrimitive),
              ((q : ℝ) / (Nat.totient q : ℝ)) *
              (‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
                ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ /
                max (1 / Real.log (x : ℝ)) |t|) :=
            Finset.mul_sum _ _ _
        _ = ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
              (fun χ => χ.IsPrimitive),
              (max (1 / Real.log (x : ℝ)) |t|)⁻¹ *
              (((q : ℝ) / (Nat.totient q : ℝ)) *
                (‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
                  ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖)) := by
            apply Finset.sum_congr rfl
            intro χ _
            rw [div_eq_mul_inv]
            ring
        _ = (max (1 / Real.log (x : ℝ)) |t|)⁻¹ *
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
                (fun χ => χ.IsPrimitive),
                ((q : ℝ) / (Nat.totient q : ℝ)) *
                (‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
                  ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖) :=
            (Finset.mul_sum _ _ _).symm
        _ = (max (1 / Real.log (x : ℝ)) |t|)⁻¹ *
            (((q : ℝ) / (Nat.totient q : ℝ)) *
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
                (fun χ => χ.IsPrimitive),
                ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
                  ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖) := by
            rw [← Finset.mul_sum]
    calc (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            (fun χ => χ.IsPrimitive),
            ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
              ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ /
              max (1 / Real.log (x : ℝ)) |t|)
        = ∑ q ∈ Finset.Icc 1 Q, (max (1 / Real.log (x : ℝ)) |t|)⁻¹ *
            (((q : ℝ) / (Nat.totient q : ℝ)) *
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
                (fun χ => χ.IsPrimitive),
                ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
                  ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖) :=
          Finset.sum_congr rfl h1
      _ = (max (1 / Real.log (x : ℝ)) |t|)⁻¹ *
          ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
              (fun χ => χ.IsPrimitive),
              ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
                ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (max (1 / Real.log (x : ℝ)) |t|)⁻¹ *
          (Real.sqrt (((Q : ℝ)^2 + 2 * Real.pi * ((M / 2 : ℕ) : ℝ)) *
              ∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
            Real.sqrt (((Q : ℝ)^2 + 2 * Real.pi * ((N / 2 : ℕ) : ℝ)) *
              ∑ n ∈ Finset.Icc 1 N, ‖g n‖^2)) :=
          mul_le_mul_of_nonneg_left hfm hmnormnn
      _ = (Real.sqrt (((Q : ℝ)^2 + 2 * Real.pi * ((M / 2 : ℕ) : ℝ)) *
              ∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
            Real.sqrt (((Q : ℝ)^2 + 2 * Real.pi * ((N / 2 : ℕ) : ℝ)) *
              ∑ n ∈ Finset.Icc 1 N, ‖g n‖^2)) *
          (max (1 / Real.log (x : ℝ)) |t|)⁻¹ := by ring
  -- integrability of the comparison function
  have hxcrit : (0 : ℝ) < 1 / Real.log (x : ℝ) := by positivity
  have hintRHS : IntervalIntegrable (fun t : ℝ =>
        (Real.sqrt (((Q : ℝ)^2 + 2 * Real.pi * ((M / 2 : ℕ) : ℝ)) *
              ∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
            Real.sqrt (((Q : ℝ)^2 + 2 * Real.pi * ((N / 2 : ℕ) : ℝ)) *
              ∑ n ∈ Finset.Icc 1 N, ‖g n‖^2)) *
          (max (1 / Real.log (x : ℝ)) |t|)⁻¹)
      MeasureTheory.volume (-((x : ℝ)^2)) ((x : ℝ)^2) := by
    have hcont : Continuous fun t : ℝ => (max (1 / Real.log (x : ℝ)) |t|)⁻¹ :=
      inv_max_continuous _ hxcrit
    exact (hcont.intervalIntegrable _ _).const_mul _
  have hab : (-((x : ℝ)^2)) ≤ ((x : ℝ)^2) :=
    (neg_nonpos.mpr (sq_nonneg (x : ℝ))).trans (sq_nonneg (x : ℝ))
  -- the c0-free key bound
  have key : (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          (fun χ => χ.IsPrimitive),
          (∫ t in (-((x : ℝ)^2))..((x : ℝ)^2),
            ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
              ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ /
              max (1 / Real.log (x : ℝ)) |t|))
      ≤ (2 + 6 * Real.log (x : ℝ)) *
        (Real.sqrt (((Q : ℝ)^2 + 2 * Real.pi * ((M / 2 : ℕ) : ℝ)) *
            ∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
          Real.sqrt (((Q : ℝ)^2 + 2 * Real.pi * ((N / 2 : ℕ) : ℝ)) *
            ∑ n ∈ Finset.Icc 1 N, ‖g n‖^2)) := by
    calc (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            (fun χ => χ.IsPrimitive),
            (∫ t in (-((x : ℝ)^2))..((x : ℝ)^2),
              ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
                ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ /
                max (1 / Real.log (x : ℝ)) |t|))
        = ∫ t in (-((x : ℝ)^2))..((x : ℝ)^2),
          ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
              (fun χ => χ.IsPrimitive),
              ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
                ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ /
                max (1 / Real.log (x : ℝ)) |t| := hrewrite
      _ ≤ ∫ t in (-((x : ℝ)^2))..((x : ℝ)^2),
          (Real.sqrt (((Q : ℝ)^2 + 2 * Real.pi * ((M / 2 : ℕ) : ℝ)) *
              ∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
            Real.sqrt (((Q : ℝ)^2 + 2 * Real.pi * ((N / 2 : ℕ) : ℝ)) *
              ∑ n ∈ Finset.Icc 1 N, ‖g n‖^2)) *
          (max (1 / Real.log (x : ℝ)) |t|)⁻¹ :=
          intervalIntegral.integral_mono_on hab hinttotal hintRHS hpoint
      _ = (Real.sqrt (((Q : ℝ)^2 + 2 * Real.pi * ((M / 2 : ℕ) : ℝ)) *
              ∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
            Real.sqrt (((Q : ℝ)^2 + 2 * Real.pi * ((N / 2 : ℕ) : ℝ)) *
              ∑ n ∈ Finset.Icc 1 N, ‖g n‖^2)) *
          (∫ t in (-((x : ℝ)^2))..((x : ℝ)^2),
            (max (1 / Real.log (x : ℝ)) |t|)⁻¹) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (Real.sqrt (((Q : ℝ)^2 + 2 * Real.pi * ((M / 2 : ℕ) : ℝ)) *
              ∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
            Real.sqrt (((Q : ℝ)^2 + 2 * Real.pi * ((N / 2 : ℕ) : ℝ)) *
              ∑ n ∈ Finset.Icc 1 N, ‖g n‖^2)) *
          (2 + 6 * Real.log (x : ℝ)) :=
          mul_le_mul_of_nonneg_left (integral_inv_max_le x hx) hB0nn
      _ = (2 + 6 * Real.log (x : ℝ)) *
          (Real.sqrt (((Q : ℝ)^2 + 2 * Real.pi * ((M / 2 : ℕ) : ℝ)) *
              ∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
            Real.sqrt (((Q : ℝ)^2 + 2 * Real.pi * ((N / 2 : ℕ) : ℝ)) *
              ∑ n ∈ Finset.Icc 1 N, ‖g n‖^2)) := by ring
  -- factor c0 out of the goal and multiply through
  have hfactor : ∀ q ∈ Finset.Icc 1 Q,
      ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            (fun χ => χ.IsPrimitive),
            (Real.exp 2 / (2 * Real.pi)) *
              (∫ t in (-((x : ℝ)^2))..((x : ℝ)^2),
                ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
                  ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ /
                  max (1 / Real.log (x : ℝ)) |t|)
        = (Real.exp 2 / (2 * Real.pi)) *
          (((q : ℝ) / (Nat.totient q : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
              (fun χ => χ.IsPrimitive),
              (∫ t in (-((x : ℝ)^2))..((x : ℝ)^2),
                ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
                  ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ /
                  max (1 / Real.log (x : ℝ)) |t|)) := by
    intro q hq
    calc ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            (fun χ => χ.IsPrimitive),
            (Real.exp 2 / (2 * Real.pi)) *
              (∫ t in (-((x : ℝ)^2))..((x : ℝ)^2),
                ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
                  ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ /
                  max (1 / Real.log (x : ℝ)) |t|)
        = ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            (fun χ => χ.IsPrimitive),
            (Real.exp 2 / (2 * Real.pi)) *
            (((q : ℝ) / (Nat.totient q : ℝ)) *
              (∫ t in (-((x : ℝ)^2))..((x : ℝ)^2),
                ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
                  ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ /
                  max (1 / Real.log (x : ℝ)) |t|)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro χ _
          ring
      _ = (Real.exp 2 / (2 * Real.pi)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            (fun χ => χ.IsPrimitive),
            (((q : ℝ) / (Nat.totient q : ℝ)) *
              (∫ t in (-((x : ℝ)^2))..((x : ℝ)^2),
                ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
                  ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ /
                  max (1 / Real.log (x : ℝ)) |t|)) :=
          (Finset.mul_sum _ _ _).symm
      _ = (Real.exp 2 / (2 * Real.pi)) *
          (((q : ℝ) / (Nat.totient q : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
              (fun χ => χ.IsPrimitive),
              (∫ t in (-((x : ℝ)^2))..((x : ℝ)^2),
                ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
                  ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ /
                  max (1 / Real.log (x : ℝ)) |t|)) := by
          rw [← Finset.mul_sum]
  calc ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          (fun χ => χ.IsPrimitive),
          (Real.exp 2 / (2 * Real.pi)) *
            (∫ t in (-((x : ℝ)^2))..((x : ℝ)^2),
              ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
                ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ /
                max (1 / Real.log (x : ℝ)) |t|)
      = ∑ q ∈ Finset.Icc 1 Q, (Real.exp 2 / (2 * Real.pi)) *
          (((q : ℝ) / (Nat.totient q : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
              (fun χ => χ.IsPrimitive),
              (∫ t in (-((x : ℝ)^2))..((x : ℝ)^2),
                ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
                  ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ /
                  max (1 / Real.log (x : ℝ)) |t|)) :=
        Finset.sum_congr rfl hfactor
    _ = (Real.exp 2 / (2 * Real.pi)) *
        ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            (fun χ => χ.IsPrimitive),
            (∫ t in (-((x : ℝ)^2))..((x : ℝ)^2),
              ‖twistedF q M (1 / Real.log (x : ℝ)) t f χ‖ *
                ‖twistedG q N (1 / Real.log (x : ℝ)) t g χ‖ /
                max (1 / Real.log (x : ℝ)) |t|) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (Real.exp 2 / (2 * Real.pi)) *
        ((2 + 6 * Real.log (x : ℝ)) *
          (Real.sqrt (((Q : ℝ)^2 + 2 * Real.pi * ((M / 2 : ℕ) : ℝ)) *
              ∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
            Real.sqrt (((Q : ℝ)^2 + 2 * Real.pi * ((N / 2 : ℕ) : ℝ)) *
              ∑ n ∈ Finset.Icc 1 N, ‖g n‖^2))) :=
        mul_le_mul_of_nonneg_left key hc0nn
    _ = (Real.exp 2 / (2 * Real.pi)) * (2 + 6 * Real.log (x : ℝ)) *
        Real.sqrt (((Q : ℝ)^2 + 2 * Real.pi * ((M / 2 : ℕ) : ℝ)) *
          ∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
        Real.sqrt (((Q : ℝ)^2 + 2 * Real.pi * ((N / 2 : ℕ) : ℝ)) *
          ∑ n ∈ Finset.Icc 1 N, ‖g n‖^2) := by ring

-- assumes probe A lemmas are already in TypeII.lean:
-- sqrt_add_le_add_sqrt_of_nonneg, primitive_char_card_le, two_mul_cast_div_two_le,
-- sum_norm_sq_trunc_mono, two_add_six_log_le_nine_log, sqrt_pi_le_pi,
-- sqrt_sieve_factor_le

/-- **Relaxation of the twisted first-moment factor to the bracket form** —
the floors and truncated supports are expanded back, and the geometric
mean of the sieve factors opens into the four-term bracket times π. -/
theorem first_moment_factor_relax (M N x Q : ℕ) (f g : ℕ → ℂ) :
    Real.sqrt (((Q : ℝ)^2 + 2 * Real.pi * (((min M x) / 2 : ℕ) : ℝ)) *
        ∑ m ∈ Finset.Icc 1 (min M x), ‖truncAt x f m‖^2) *
      Real.sqrt (((Q : ℝ)^2 + 2 * Real.pi * (((min N x) / 2 : ℕ) : ℝ)) *
        ∑ n ∈ Finset.Icc 1 (min N x), ‖truncAt x g n‖^2)
    ≤ Real.pi * (Real.sqrt ((M : ℝ) * N) + (Q : ℝ) * Real.sqrt M +
          (Q : ℝ) * Real.sqrt N + (Q : ℝ)^2) *
        Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
        Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖^2) := by
  have hpi : (0 : ℝ) ≤ Real.pi := le_of_lt Real.pi_pos
  -- the floor factors relax to πM, πN
  have hfloorM : 2 * (((min M x) / 2 : ℕ) : ℝ) ≤ (M : ℝ) :=
    le_trans (two_mul_cast_div_two_le (min M x)) (by exact_mod_cast min_le_left M x)
  have hfloorN : 2 * (((min N x) / 2 : ℕ) : ℝ) ≤ (N : ℝ) :=
    le_trans (two_mul_cast_div_two_le (min N x)) (by exact_mod_cast min_le_left N x)
  have hfac1 : (Q : ℝ)^2 + 2 * Real.pi * (((min M x) / 2 : ℕ) : ℝ)
      ≤ (Q : ℝ)^2 + Real.pi * M := by
    have e1 : (2 : ℝ) * Real.pi * (((min M x) / 2 : ℕ) : ℝ)
        = Real.pi * (2 * (((min M x) / 2 : ℕ) : ℝ)) := by ring
    have h1 : Real.pi * (2 * (((min M x) / 2 : ℕ) : ℝ)) ≤ Real.pi * (M : ℝ) :=
      mul_le_mul_of_nonneg_left hfloorM hpi
    rw [e1]
    linarith
  have hfac2 : (Q : ℝ)^2 + 2 * Real.pi * (((min N x) / 2 : ℕ) : ℝ)
      ≤ (Q : ℝ)^2 + Real.pi * N := by
    have e1 : (2 : ℝ) * Real.pi * (((min N x) / 2 : ℕ) : ℝ)
        = Real.pi * (2 * (((min N x) / 2 : ℕ) : ℝ)) := by ring
    have h1 : Real.pi * (2 * (((min N x) / 2 : ℕ) : ℝ)) ≤ Real.pi * (N : ℝ) :=
      mul_le_mul_of_nonneg_left hfloorN hpi
    rw [e1]
    linarith
  -- the truncated ℓ² sums relax
  have hSf : ∑ m ∈ Finset.Icc 1 (min M x), ‖truncAt x f m‖^2
      ≤ ∑ m ∈ Finset.Icc 1 M, ‖f m‖^2 := sum_norm_sq_trunc_mono x M f
  have hSg : ∑ n ∈ Finset.Icc 1 (min N x), ‖truncAt x g n‖^2
      ≤ ∑ n ∈ Finset.Icc 1 N, ‖g n‖^2 := sum_norm_sq_trunc_mono x N g
  have hSf'nn : (0 : ℝ) ≤ ∑ m ∈ Finset.Icc 1 (min M x), ‖truncAt x f m‖^2 :=
    Finset.sum_nonneg fun m _ => sq_nonneg _
  have hSg'nn : (0 : ℝ) ≤ ∑ n ∈ Finset.Icc 1 (min N x), ‖truncAt x g n‖^2 :=
    Finset.sum_nonneg fun n _ => sq_nonneg _
  have hfac1tgt_nn : (0 : ℝ) ≤ (Q : ℝ)^2 + Real.pi * M := by positivity
  have hfac2tgt_nn : (0 : ℝ) ≤ (Q : ℝ)^2 + Real.pi * N := by positivity
  -- the inside-sqrt products relax
  have hprod1 : ((Q : ℝ)^2 + 2 * Real.pi * (((min M x) / 2 : ℕ) : ℝ)) *
        ∑ m ∈ Finset.Icc 1 (min M x), ‖truncAt x f m‖^2
      ≤ ((Q : ℝ)^2 + Real.pi * M) * ∑ m ∈ Finset.Icc 1 M, ‖f m‖^2 :=
    mul_le_mul hfac1 hSf hSf'nn hfac1tgt_nn
  have hprod2 : ((Q : ℝ)^2 + 2 * Real.pi * (((min N x) / 2 : ℕ) : ℝ)) *
        ∑ n ∈ Finset.Icc 1 (min N x), ‖truncAt x g n‖^2
      ≤ ((Q : ℝ)^2 + Real.pi * N) * ∑ n ∈ Finset.Icc 1 N, ‖g n‖^2 :=
    mul_le_mul hfac2 hSg hSg'nn hfac2tgt_nn
  -- square-root monotonicity and product
  have hs1 := Real.sqrt_le_sqrt hprod1
  have hs2 := Real.sqrt_le_sqrt hprod2
  have hsprod : Real.sqrt (((Q : ℝ)^2 + 2 * Real.pi * (((min M x) / 2 : ℕ) : ℝ)) *
        ∑ m ∈ Finset.Icc 1 (min M x), ‖truncAt x f m‖^2) *
      Real.sqrt (((Q : ℝ)^2 + 2 * Real.pi * (((min N x) / 2 : ℕ) : ℝ)) *
        ∑ n ∈ Finset.Icc 1 (min N x), ‖truncAt x g n‖^2)
    ≤ Real.sqrt (((Q : ℝ)^2 + Real.pi * M) * ∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
      Real.sqrt (((Q : ℝ)^2 + Real.pi * N) * ∑ n ∈ Finset.Icc 1 N, ‖g n‖^2) :=
    mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  -- factor the square roots apart and regroup
  have hfactor : Real.sqrt (((Q : ℝ)^2 + Real.pi * M) * ∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
        Real.sqrt (((Q : ℝ)^2 + Real.pi * N) * ∑ n ∈ Finset.Icc 1 N, ‖g n‖^2)
      = Real.sqrt (((Q : ℝ)^2 + Real.pi * M) * ((Q : ℝ)^2 + Real.pi * N)) *
        (Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
          Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖^2)) := by
    have e3 : Real.sqrt ((Q : ℝ)^2 + Real.pi * M) * Real.sqrt ((Q : ℝ)^2 + Real.pi * N)
        = Real.sqrt (((Q : ℝ)^2 + Real.pi * M) * ((Q : ℝ)^2 + Real.pi * N)) :=
      (Real.sqrt_mul hfac1tgt_nn _).symm
    rw [Real.sqrt_mul hfac1tgt_nn _, Real.sqrt_mul hfac2tgt_nn _, mul_mul_mul_comm, e3]
  -- apply the sieve expansion
  have hexp := sqrt_sieve_factor_le M N Q
  have hKnn : (0 : ℝ) ≤ Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
      Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖^2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc Real.sqrt (((Q : ℝ)^2 + 2 * Real.pi * (((min M x) / 2 : ℕ) : ℝ)) *
        ∑ m ∈ Finset.Icc 1 (min M x), ‖truncAt x f m‖^2) *
      Real.sqrt (((Q : ℝ)^2 + 2 * Real.pi * (((min N x) / 2 : ℕ) : ℝ)) *
        ∑ n ∈ Finset.Icc 1 (min N x), ‖truncAt x g n‖^2)
      ≤ Real.sqrt (((Q : ℝ)^2 + Real.pi * M) * ∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
        Real.sqrt (((Q : ℝ)^2 + Real.pi * N) * ∑ n ∈ Finset.Icc 1 N, ‖g n‖^2) := hsprod
    _ = Real.sqrt (((Q : ℝ)^2 + Real.pi * M) * ((Q : ℝ)^2 + Real.pi * N)) *
        (Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
          Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖^2)) := hfactor
    _ ≤ (Real.pi * (Real.sqrt ((M : ℝ) * N) + (Q : ℝ) * Real.sqrt M +
          (Q : ℝ) * Real.sqrt N + (Q : ℝ)^2)) *
        (Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
          Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖^2)) :=
        mul_le_mul_of_nonneg_right hexp hKnn
    _ = Real.pi * (Real.sqrt ((M : ℝ) * N) + (Q : ℝ) * Real.sqrt M +
          (Q : ℝ) * Real.sqrt N + (Q : ℝ)^2) *
        Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
        Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖^2) := by ring

/-- **The explicit constant** — the main-term coefficient `(9/2)e²` plus the
error coefficient `10e²/log 2` is at most 150. Numerically:
`(9/2)e² ≈ 33.2508` and `10e²/log 2 ≈ 106.587`, total `≈ 139.84`. -/
theorem typeII_constants_le_150 :
    (9/2) * Real.exp 2 + 10 * Real.exp 2 / Real.log 2 ≤ 150 := by
  have he2 : Real.exp 2 < (7.3890561 : ℝ) := by
    have h1 : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
    have hpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 from by norm_num, Real.exp_add]
    rw [e]
    nlinarith [h1, hpos]
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2pos : (0 : ℝ) < Real.log 2 := by linarith
  have hp1 : (9/2) * Real.exp 2 ≤ 34 := by nlinarith [he2]
  have hp2 : 10 * Real.exp 2 / Real.log 2 ≤ 107 := by
    rw [div_le_iff₀ hlog2pos]
    nlinarith [he2, hlog2]
  linarith [hp1, hp2]

/-- **Theorem 26.6 in the form the proof gives** — the type-II character-sum
estimate with the bracket `√(MN) + Q√M + Q√N + Q²`, the expansion the
arrangement produces. The constant 150 is explicit: the main term contributes
`(e²/2π)·9·π = (9/2)e² < 34` through the sieve expansion and the logarithmic
integral, the Perron error contributes `10e²/log 2 < 107` after the truncated
lengths are absorbed by `√(M'N') ≤ x` and `log x ≥ log 2` converts the
error into the `log x` shape. This is a general-sequence inequality — no
prime content, no distribution statement. -/
theorem typeIICharacterSum_holds_QsqrtM (M N x Q : ℕ) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hx : 2 ≤ x) (hQ : 1 ≤ Q) (f g : ℕ → ℂ)
    (hf : ∀ m : ℕ, m ∉ Finset.Icc 1 M → f m = 0)
    (hg : ∀ n : ℕ, n ∉ Finset.Icc 1 N → g n = 0) :
    ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          (fun χ => χ.IsPrimitive),
          maxTruncatedCharSum q x (dirichletConvC f g) χ
      ≤ 150 * (Real.sqrt ((M : ℝ) * N) + (Q : ℝ) * Real.sqrt M +
            (Q : ℝ) * Real.sqrt N + (Q : ℝ)^2) *
          Real.log x *
          Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
          Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖^2) := by
  have hxR : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hxlog : (0 : ℝ) < Real.log (x : ℝ) := Real.log_pos (by linarith)
  have hM' : 1 ≤ min M x := le_min hM (by omega)
  have hN' : 1 ≤ min N x := le_min hN (by omega)
  have hM'x : min M x ≤ x := min_le_right M x
  have hN'x : min N x ≤ x := min_le_right N x
  -- nonnegativity facts used throughout
  have hSfnn : (0 : ℝ) ≤ Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) := Real.sqrt_nonneg _
  have hSgnn : (0 : ℝ) ≤ Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖^2) := Real.sqrt_nonneg _
  have hKnn : (0 : ℝ) ≤ Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
      Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖^2) := mul_nonneg hSfnn hSgnn
  have hbracketnn : (0 : ℝ) ≤ Real.sqrt ((M : ℝ) * N) + (Q : ℝ) * Real.sqrt M +
      (Q : ℝ) * Real.sqrt N + (Q : ℝ)^2 := by positivity
  -- step 0: per-(q,χ), the truncated sequences control the maximum
  have hper : ∀ q ∈ Finset.Icc 1 Q,
      ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
        (fun χ => χ.IsPrimitive),
        maxTruncatedCharSum q x (dirichletConvC f g) χ
          ≤ (Real.exp 2 / (2 * Real.pi)) *
              (∫ t in (-((x : ℝ)^2))..((x : ℝ)^2),
                ‖twistedF q (min M x) (1 / Real.log (x : ℝ)) t (truncAt x f) χ‖ *
                  ‖twistedG q (min N x) (1 / Real.log (x : ℝ)) t (truncAt x g) χ‖ /
                  max (1 / Real.log (x : ℝ)) |t|) +
            (8 * Real.exp 2 * ((x : ℝ) + 1/2) / (x : ℝ)^2) *
              (∑ m ∈ Finset.Icc 1 (min M x), ‖truncAt x f m‖) *
              (∑ n ∈ Finset.Icc 1 (min N x), ‖truncAt x g n‖) := by
    intro q hq χ hχ
    rw [← maxTruncatedCharSum_truncAt q x f g χ]
    exact maxTruncated_le_uniform q (min M x) (min N x) x hx
      (truncAt x f) (truncAt x g) χ
      (support_truncAt x M f hf) (support_truncAt x N g hg)
  -- step 1: sum the per-pair bounds
  have hsumle : ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          (fun χ => χ.IsPrimitive),
          maxTruncatedCharSum q x (dirichletConvC f g) χ
      ≤ ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          (fun χ => χ.IsPrimitive),
          ((Real.exp 2 / (2 * Real.pi)) *
              (∫ t in (-((x : ℝ)^2))..((x : ℝ)^2),
                ‖twistedF q (min M x) (1 / Real.log (x : ℝ)) t (truncAt x f) χ‖ *
                  ‖twistedG q (min N x) (1 / Real.log (x : ℝ)) t (truncAt x g) χ‖ /
                  max (1 / Real.log (x : ℝ)) |t|) +
            (8 * Real.exp 2 * ((x : ℝ) + 1/2) / (x : ℝ)^2) *
              (∑ m ∈ Finset.Icc 1 (min M x), ‖truncAt x f m‖) *
              (∑ n ∈ Finset.Icc 1 (min N x), ‖truncAt x g n‖)) := by
    apply Finset.sum_le_sum
    intro q hq
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Finset.sum_le_sum fun χ hχ => hper q hq χ hχ
  -- step 2: split into the main and error sums
  have hsplit : (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          (fun χ => χ.IsPrimitive),
          ((Real.exp 2 / (2 * Real.pi)) *
              (∫ t in (-((x : ℝ)^2))..((x : ℝ)^2),
                ‖twistedF q (min M x) (1 / Real.log (x : ℝ)) t (truncAt x f) χ‖ *
                  ‖twistedG q (min N x) (1 / Real.log (x : ℝ)) t (truncAt x g) χ‖ /
                  max (1 / Real.log (x : ℝ)) |t|) +
            (8 * Real.exp 2 * ((x : ℝ) + 1/2) / (x : ℝ)^2) *
              (∑ m ∈ Finset.Icc 1 (min M x), ‖truncAt x f m‖) *
              (∑ n ∈ Finset.Icc 1 (min N x), ‖truncAt x g n‖)))
      = (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            (fun χ => χ.IsPrimitive),
            (Real.exp 2 / (2 * Real.pi)) *
              (∫ t in (-((x : ℝ)^2))..((x : ℝ)^2),
                ‖twistedF q (min M x) (1 / Real.log (x : ℝ)) t (truncAt x f) χ‖ *
                  ‖twistedG q (min N x) (1 / Real.log (x : ℝ)) t (truncAt x g) χ‖ /
                  max (1 / Real.log (x : ℝ)) |t|)) +
        (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            (fun χ => χ.IsPrimitive),
            (8 * Real.exp 2 * ((x : ℝ) + 1/2) / (x : ℝ)^2) *
              (∑ m ∈ Finset.Icc 1 (min M x), ‖truncAt x f m‖) *
              (∑ n ∈ Finset.Icc 1 (min N x), ‖truncAt x g n‖)) := by
    have hper2 : ∀ q ∈ Finset.Icc 1 Q,
        ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            (fun χ => χ.IsPrimitive),
            ((Real.exp 2 / (2 * Real.pi)) *
                (∫ t in (-((x : ℝ)^2))..((x : ℝ)^2),
                  ‖twistedF q (min M x) (1 / Real.log (x : ℝ)) t (truncAt x f) χ‖ *
                    ‖twistedG q (min N x) (1 / Real.log (x : ℝ)) t (truncAt x g) χ‖ /
                    max (1 / Real.log (x : ℝ)) |t|) +
              (8 * Real.exp 2 * ((x : ℝ) + 1/2) / (x : ℝ)^2) *
                (∑ m ∈ Finset.Icc 1 (min M x), ‖truncAt x f m‖) *
                (∑ n ∈ Finset.Icc 1 (min N x), ‖truncAt x g n‖))
        = ((q : ℝ) / (Nat.totient q : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
              (fun χ => χ.IsPrimitive),
              (Real.exp 2 / (2 * Real.pi)) *
                (∫ t in (-((x : ℝ)^2))..((x : ℝ)^2),
                  ‖twistedF q (min M x) (1 / Real.log (x : ℝ)) t (truncAt x f) χ‖ *
                    ‖twistedG q (min N x) (1 / Real.log (x : ℝ)) t (truncAt x g) χ‖ /
                    max (1 / Real.log (x : ℝ)) |t|) +
          ((q : ℝ) / (Nat.totient q : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
              (fun χ => χ.IsPrimitive),
              (8 * Real.exp 2 * ((x : ℝ) + 1/2) / (x : ℝ)^2) *
                (∑ m ∈ Finset.Icc 1 (min M x), ‖truncAt x f m‖) *
                (∑ n ∈ Finset.Icc 1 (min N x), ‖truncAt x g n‖) := by
      intro q hq
      rw [Finset.sum_add_distrib, mul_add]
    calc (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            (fun χ => χ.IsPrimitive),
            ((Real.exp 2 / (2 * Real.pi)) *
                (∫ t in (-((x : ℝ)^2))..((x : ℝ)^2),
                  ‖twistedF q (min M x) (1 / Real.log (x : ℝ)) t (truncAt x f) χ‖ *
                    ‖twistedG q (min N x) (1 / Real.log (x : ℝ)) t (truncAt x g) χ‖ /
                    max (1 / Real.log (x : ℝ)) |t|) +
              (8 * Real.exp 2 * ((x : ℝ) + 1/2) / (x : ℝ)^2) *
                (∑ m ∈ Finset.Icc 1 (min M x), ‖truncAt x f m‖) *
                (∑ n ∈ Finset.Icc 1 (min N x), ‖truncAt x g n‖)))
        = ∑ q ∈ Finset.Icc 1 Q,
            (((q : ℝ) / (Nat.totient q : ℝ)) *
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
                (fun χ => χ.IsPrimitive),
                (Real.exp 2 / (2 * Real.pi)) *
                  (∫ t in (-((x : ℝ)^2))..((x : ℝ)^2),
                    ‖twistedF q (min M x) (1 / Real.log (x : ℝ)) t (truncAt x f) χ‖ *
                      ‖twistedG q (min N x) (1 / Real.log (x : ℝ)) t (truncAt x g) χ‖ /
                      max (1 / Real.log (x : ℝ)) |t|) +
            ((q : ℝ) / (Nat.totient q : ℝ)) *
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
                (fun χ => χ.IsPrimitive),
                (8 * Real.exp 2 * ((x : ℝ) + 1/2) / (x : ℝ)^2) *
                  (∑ m ∈ Finset.Icc 1 (min M x), ‖truncAt x f m‖) *
                  (∑ n ∈ Finset.Icc 1 (min N x), ‖truncAt x g n‖)) :=
          Finset.sum_congr rfl hper2
      _ = (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
              (fun χ => χ.IsPrimitive),
              (Real.exp 2 / (2 * Real.pi)) *
                (∫ t in (-((x : ℝ)^2))..((x : ℝ)^2),
                  ‖twistedF q (min M x) (1 / Real.log (x : ℝ)) t (truncAt x f) χ‖ *
                    ‖twistedG q (min N x) (1 / Real.log (x : ℝ)) t (truncAt x g) χ‖ /
                    max (1 / Real.log (x : ℝ)) |t|)) +
          (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
              (fun χ => χ.IsPrimitive),
              (8 * Real.exp 2 * ((x : ℝ) + 1/2) / (x : ℝ)^2) *
                (∑ m ∈ Finset.Icc 1 (min M x), ‖truncAt x f m‖) *
                (∑ n ∈ Finset.Icc 1 (min N x), ‖truncAt x g n‖)) :=
          Finset.sum_add_distrib
  -- step 3: the main piece, through the interchange and the relaxation
  have hmainsum := typeII_main_sum_le (min M x) (min N x) x Q hM' hN' hx hQ
    (truncAt x f) (truncAt x g) (support_truncAt x M f hf) (support_truncAt x N g hg)
  have hfactor_relax := first_moment_factor_relax M N x Q f g
  have hlogstep := two_add_six_log_le_nine_log x hx
  have hc0nn : (0 : ℝ) ≤ Real.exp 2 / (2 * Real.pi) := by positivity
  have hlogxnn : (0 : ℝ) ≤ Real.log (x : ℝ) := le_of_lt hxlog
  -- the coefficient collapse c0·π = e²/2
  have hc0pi : (Real.exp 2 / (2 * Real.pi)) * Real.pi = Real.exp 2 / 2 := by
    field_simp
  have hmain : (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          (fun χ => χ.IsPrimitive),
          (Real.exp 2 / (2 * Real.pi)) *
            (∫ t in (-((x : ℝ)^2))..((x : ℝ)^2),
              ‖twistedF q (min M x) (1 / Real.log (x : ℝ)) t (truncAt x f) χ‖ *
                ‖twistedG q (min N x) (1 / Real.log (x : ℝ)) t (truncAt x g) χ‖ /
                max (1 / Real.log (x : ℝ)) |t|))
      ≤ (9/2) * Real.exp 2 * (Real.sqrt ((M : ℝ) * N) + (Q : ℝ) * Real.sqrt M +
          (Q : ℝ) * Real.sqrt N + (Q : ℝ)^2) * Real.log (x : ℝ) *
        (Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
          Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖^2)) := by
    -- then the factor relaxation, in the right-nested form the API produces
    have hstep_b : (Real.exp 2 / (2 * Real.pi)) * (9 * Real.log (x : ℝ)) *
        (Real.sqrt (((Q : ℝ)^2 + 2 * Real.pi * (((min M x) / 2 : ℕ) : ℝ)) *
            ∑ m ∈ Finset.Icc 1 (min M x), ‖truncAt x f m‖^2) *
          Real.sqrt (((Q : ℝ)^2 + 2 * Real.pi * (((min N x) / 2 : ℕ) : ℝ)) *
            ∑ n ∈ Finset.Icc 1 (min N x), ‖truncAt x g n‖^2))
      ≤ (Real.exp 2 / (2 * Real.pi)) * (9 * Real.log (x : ℝ)) *
        (Real.pi * (Real.sqrt ((M : ℝ) * N) + (Q : ℝ) * Real.sqrt M +
            (Q : ℝ) * Real.sqrt N + (Q : ℝ)^2) *
          Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
          Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖^2)) := by
      have h1 : (0 : ℝ) ≤ (Real.exp 2 / (2 * Real.pi)) * (9 * Real.log (x : ℝ)) := by positivity
      exact mul_le_mul_of_nonneg_left hfactor_relax h1
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    calc (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            (fun χ => χ.IsPrimitive),
            (Real.exp 2 / (2 * Real.pi)) *
              (∫ t in (-((x : ℝ)^2))..((x : ℝ)^2),
                ‖twistedF q (min M x) (1 / Real.log (x : ℝ)) t (truncAt x f) χ‖ *
                  ‖twistedG q (min N x) (1 / Real.log (x : ℝ)) t (truncAt x g) χ‖ /
                  max (1 / Real.log (x : ℝ)) |t|))
        ≤ (Real.exp 2 / (2 * Real.pi)) * (2 + 6 * Real.log (x : ℝ)) *
          Real.sqrt (((Q : ℝ)^2 + 2 * Real.pi * (((min M x) / 2 : ℕ) : ℝ)) *
            ∑ m ∈ Finset.Icc 1 (min M x), ‖truncAt x f m‖^2) *
          Real.sqrt (((Q : ℝ)^2 + 2 * Real.pi * (((min N x) / 2 : ℕ) : ℝ)) *
            ∑ n ∈ Finset.Icc 1 (min N x), ‖truncAt x g n‖^2) := hmainsum
      _ = ((Real.exp 2 / (2 * Real.pi)) * (2 + 6 * Real.log (x : ℝ))) *
          (Real.sqrt (((Q : ℝ)^2 + 2 * Real.pi * (((min M x) / 2 : ℕ) : ℝ)) *
              ∑ m ∈ Finset.Icc 1 (min M x), ‖truncAt x f m‖^2) *
            Real.sqrt (((Q : ℝ)^2 + 2 * Real.pi * (((min N x) / 2 : ℕ) : ℝ)) *
              ∑ n ∈ Finset.Icc 1 (min N x), ‖truncAt x g n‖^2)) := by ring
      _ ≤ ((Real.exp 2 / (2 * Real.pi)) * (9 * Real.log (x : ℝ))) *
          (Real.sqrt (((Q : ℝ)^2 + 2 * Real.pi * (((min M x) / 2 : ℕ) : ℝ)) *
              ∑ m ∈ Finset.Icc 1 (min M x), ‖truncAt x f m‖^2) *
            Real.sqrt (((Q : ℝ)^2 + 2 * Real.pi * (((min N x) / 2 : ℕ) : ℝ)) *
              ∑ n ∈ Finset.Icc 1 (min N x), ‖truncAt x g n‖^2)) := by
        have hspnn : (0 : ℝ) ≤ Real.sqrt (((Q : ℝ)^2 + 2 * Real.pi * (((min M x) / 2 : ℕ) : ℝ)) *
              ∑ m ∈ Finset.Icc 1 (min M x), ‖truncAt x f m‖^2) *
            Real.sqrt (((Q : ℝ)^2 + 2 * Real.pi * (((min N x) / 2 : ℕ) : ℝ)) *
              ∑ n ∈ Finset.Icc 1 (min N x), ‖truncAt x g n‖^2) :=
          mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        have h1 : (Real.exp 2 / (2 * Real.pi)) * (2 + 6 * Real.log (x : ℝ))
            ≤ (Real.exp 2 / (2 * Real.pi)) * (9 * Real.log (x : ℝ)) :=
          mul_le_mul_of_nonneg_left hlogstep hc0nn
        exact mul_le_mul_of_nonneg_right h1 hspnn
      _ = (Real.exp 2 / (2 * Real.pi)) * (9 * Real.log (x : ℝ)) *
          (Real.sqrt (((Q : ℝ)^2 + 2 * Real.pi * (((min M x) / 2 : ℕ) : ℝ)) *
              ∑ m ∈ Finset.Icc 1 (min M x), ‖truncAt x f m‖^2) *
            Real.sqrt (((Q : ℝ)^2 + 2 * Real.pi * (((min N x) / 2 : ℕ) : ℝ)) *
              ∑ n ∈ Finset.Icc 1 (min N x), ‖truncAt x g n‖^2)) := by ring
      _ ≤ (Real.exp 2 / (2 * Real.pi)) * (9 * Real.log (x : ℝ)) *
          (Real.pi * (Real.sqrt ((M : ℝ) * N) + (Q : ℝ) * Real.sqrt M +
              (Q : ℝ) * Real.sqrt N + (Q : ℝ)^2) *
            Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
            Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖^2)) := hstep_b
      _ = (9/2) * Real.exp 2 * (Real.sqrt ((M : ℝ) * N) + (Q : ℝ) * Real.sqrt M +
          (Q : ℝ) * Real.sqrt N + (Q : ℝ)^2) * Real.log (x : ℝ) *
        (Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
          Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖^2)) := by
        field_simp
  -- step 4: the error piece, relaxed to the untruncated ℓ² norms
  have herrsum := typeII_error_sum_le (min M x) (min N x) x Q hx hM'x hN'x
    (truncAt x f) (truncAt x g)
  have hSf'relax : Real.sqrt (∑ m ∈ Finset.Icc 1 (min M x), ‖truncAt x f m‖^2)
      ≤ Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) :=
    Real.sqrt_le_sqrt (sum_norm_sq_trunc_mono x M f)
  have hSg'relax : Real.sqrt (∑ n ∈ Finset.Icc 1 (min N x), ‖truncAt x g n‖^2)
      ≤ Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖^2) :=
    Real.sqrt_le_sqrt (sum_norm_sq_trunc_mono x N g)
  have herr : (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          (fun χ => χ.IsPrimitive),
          (8 * Real.exp 2 * ((x : ℝ) + 1/2) / (x : ℝ)^2) *
            (∑ m ∈ Finset.Icc 1 (min M x), ‖truncAt x f m‖) *
            (∑ n ∈ Finset.Icc 1 (min N x), ‖truncAt x g n‖))
      ≤ 10 * Real.exp 2 * (Q : ℝ)^2 *
        (Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
          Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖^2)) := by
    calc (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            (fun χ => χ.IsPrimitive),
            (8 * Real.exp 2 * ((x : ℝ) + 1/2) / (x : ℝ)^2) *
              (∑ m ∈ Finset.Icc 1 (min M x), ‖truncAt x f m‖) *
              (∑ n ∈ Finset.Icc 1 (min N x), ‖truncAt x g n‖))
        ≤ 10 * Real.exp 2 * (Q : ℝ)^2 *
          Real.sqrt (∑ m ∈ Finset.Icc 1 (min M x), ‖truncAt x f m‖^2) *
          Real.sqrt (∑ n ∈ Finset.Icc 1 (min N x), ‖truncAt x g n‖^2) := herrsum
      _ ≤ 10 * Real.exp 2 * (Q : ℝ)^2 *
          (Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
            Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖^2)) := by
          have h1 : (0 : ℝ) ≤ 10 * Real.exp 2 * (Q : ℝ)^2 := by positivity
          have h2 := mul_le_mul hSf'relax hSg'relax (Real.sqrt_nonneg _) hSfnn
          calc 10 * Real.exp 2 * (Q : ℝ)^2 *
              Real.sqrt (∑ m ∈ Finset.Icc 1 (min M x), ‖truncAt x f m‖^2) *
              Real.sqrt (∑ n ∈ Finset.Icc 1 (min N x), ‖truncAt x g n‖^2)
            = (10 * Real.exp 2 * (Q : ℝ)^2) *
              (Real.sqrt (∑ m ∈ Finset.Icc 1 (min M x), ‖truncAt x f m‖^2) *
                Real.sqrt (∑ n ∈ Finset.Icc 1 (min N x), ‖truncAt x g n‖^2)) := by ring
          _ ≤ (10 * Real.exp 2 * (Q : ℝ)^2) *
              (Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
                Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖^2)) :=
              mul_le_mul_of_nonneg_left h2 h1
          _ = 10 * Real.exp 2 * (Q : ℝ)^2 *
              (Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
                Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖^2)) := by ring
  -- step 5: convert the error to the log-x shape through the bracket
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2pos : (0 : ℝ) < Real.log 2 := by linarith
  have hlog2logx : Real.log 2 ≤ Real.log (x : ℝ) := Real.log_le_log (by norm_num) hxR
  have hQ2le : (Q : ℝ)^2 ≤ Real.sqrt ((M : ℝ) * N) + (Q : ℝ) * Real.sqrt M +
      (Q : ℝ) * Real.sqrt N + (Q : ℝ)^2 := by
    have h1 : (0 : ℝ) ≤ Real.sqrt ((M : ℝ) * N) + (Q : ℝ) * Real.sqrt M +
        (Q : ℝ) * Real.sqrt N := by positivity
    linarith
  have herrconvert : 10 * Real.exp 2 * (Q : ℝ)^2 *
        (Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
          Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖^2))
      ≤ (10 * Real.exp 2 / Real.log 2) *
        (Real.sqrt ((M : ℝ) * N) + (Q : ℝ) * Real.sqrt M +
          (Q : ℝ) * Real.sqrt N + (Q : ℝ)^2) * Real.log (x : ℝ) *
        (Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
          Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖^2)) := by
    -- coefficient: 10e²·log 2 ≤ 10e²·log x, divided back through
    have hcoeff : 10 * Real.exp 2 ≤ (10 * Real.exp 2 / Real.log 2) * Real.log (x : ℝ) := by
      have hq2 : (10 * Real.exp 2 / Real.log 2) * Real.log 2 = 10 * Real.exp 2 :=
        div_mul_cancel₀ _ (ne_of_gt hlog2pos)
      calc 10 * Real.exp 2 = (10 * Real.exp 2 / Real.log 2) * Real.log 2 := hq2.symm
        _ ≤ (10 * Real.exp 2 / Real.log 2) * Real.log (x : ℝ) :=
            mul_le_mul_of_nonneg_left hlog2logx (by positivity)
    -- Q² ≤ bracket multiplies through
    have hstep1 : (10 * Real.exp 2) * ((Q : ℝ)^2 *
          (Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
            Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖^2)))
        ≤ (10 * Real.exp 2) * ((Real.sqrt ((M : ℝ) * N) + (Q : ℝ) * Real.sqrt M +
            (Q : ℝ) * Real.sqrt N + (Q : ℝ)^2) *
          (Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
            Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖^2))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_right hQ2le hKnn
    have hstep2 : ((10 * Real.exp 2 / Real.log 2) * Real.log (x : ℝ)) *
          ((Real.sqrt ((M : ℝ) * N) + (Q : ℝ) * Real.sqrt M +
            (Q : ℝ) * Real.sqrt N + (Q : ℝ)^2) *
          (Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
            Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖^2)))
        = (10 * Real.exp 2 / Real.log 2) *
          (Real.sqrt ((M : ℝ) * N) + (Q : ℝ) * Real.sqrt M +
            (Q : ℝ) * Real.sqrt N + (Q : ℝ)^2) * Real.log (x : ℝ) *
          (Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
            Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖^2)) := by ring
    have hstep3 : (10 * Real.exp 2) * ((Real.sqrt ((M : ℝ) * N) + (Q : ℝ) * Real.sqrt M +
            (Q : ℝ) * Real.sqrt N + (Q : ℝ)^2) *
          (Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
            Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖^2)))
        ≤ ((10 * Real.exp 2 / Real.log 2) * Real.log (x : ℝ)) *
          ((Real.sqrt ((M : ℝ) * N) + (Q : ℝ) * Real.sqrt M +
            (Q : ℝ) * Real.sqrt N + (Q : ℝ)^2) *
          (Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
            Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖^2))) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hbracketnn hKnn)
      exact hcoeff
    calc 10 * Real.exp 2 * (Q : ℝ)^2 *
          (Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
            Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖^2))
        = (10 * Real.exp 2) * ((Q : ℝ)^2 *
          (Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
            Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖^2))) := by ring
      _ ≤ (10 * Real.exp 2) * ((Real.sqrt ((M : ℝ) * N) + (Q : ℝ) * Real.sqrt M +
            (Q : ℝ) * Real.sqrt N + (Q : ℝ)^2) *
          (Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
            Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖^2))) := hstep1
      _ ≤ ((10 * Real.exp 2 / Real.log 2) * Real.log (x : ℝ)) *
          ((Real.sqrt ((M : ℝ) * N) + (Q : ℝ) * Real.sqrt M +
            (Q : ℝ) * Real.sqrt N + (Q : ℝ)^2) *
          (Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
            Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖^2))) := hstep3
      _ = (10 * Real.exp 2 / Real.log 2) *
          (Real.sqrt ((M : ℝ) * N) + (Q : ℝ) * Real.sqrt M +
            (Q : ℝ) * Real.sqrt N + (Q : ℝ)^2) * Real.log (x : ℝ) *
          (Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
            Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖^2)) := hstep2
  -- step 6: the final assembly
  have hconst := typeII_constants_le_150
  have hLKnn : (0 : ℝ) ≤ (Real.sqrt ((M : ℝ) * N) + (Q : ℝ) * Real.sqrt M +
      (Q : ℝ) * Real.sqrt N + (Q : ℝ)^2) * Real.log (x : ℝ) *
      (Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
        Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖^2)) := by
    have h1 : (0 : ℝ) ≤ ((Real.sqrt ((M : ℝ) * N) + (Q : ℝ) * Real.sqrt M +
        (Q : ℝ) * Real.sqrt N + (Q : ℝ)^2) * Real.log (x : ℝ)) :=
      mul_nonneg hbracketnn hlogxnn
    exact mul_nonneg h1 hKnn
  calc ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          (fun χ => χ.IsPrimitive),
          maxTruncatedCharSum q x (dirichletConvC f g) χ
      ≤ (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            (fun χ => χ.IsPrimitive),
            (Real.exp 2 / (2 * Real.pi)) *
              (∫ t in (-((x : ℝ)^2))..((x : ℝ)^2),
                ‖twistedF q (min M x) (1 / Real.log (x : ℝ)) t (truncAt x f) χ‖ *
                  ‖twistedG q (min N x) (1 / Real.log (x : ℝ)) t (truncAt x g) χ‖ /
                  max (1 / Real.log (x : ℝ)) |t|)) +
        (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            (fun χ => χ.IsPrimitive),
            (8 * Real.exp 2 * ((x : ℝ) + 1/2) / (x : ℝ)^2) *
              (∑ m ∈ Finset.Icc 1 (min M x), ‖truncAt x f m‖) *
              (∑ n ∈ Finset.Icc 1 (min N x), ‖truncAt x g n‖)) :=
        le_trans hsumle (le_of_eq hsplit)
    _ ≤ (9/2) * Real.exp 2 * (Real.sqrt ((M : ℝ) * N) + (Q : ℝ) * Real.sqrt M +
          (Q : ℝ) * Real.sqrt N + (Q : ℝ)^2) * Real.log (x : ℝ) *
          (Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
            Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖^2)) +
        (10 * Real.exp 2 / Real.log 2) * (Real.sqrt ((M : ℝ) * N) + (Q : ℝ) * Real.sqrt M +
          (Q : ℝ) * Real.sqrt N + (Q : ℝ)^2) * Real.log (x : ℝ) *
          (Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
            Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖^2)) :=
        add_le_add (le_trans hmain (le_refl _)) (le_trans herr herrconvert)
    _ ≤ 150 *
        ((Real.sqrt ((M : ℝ) * N) + (Q : ℝ) * Real.sqrt M +
          (Q : ℝ) * Real.sqrt N + (Q : ℝ)^2) * Real.log (x : ℝ) *
          (Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
            Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖^2))) := by
        have heq : (9/2) * Real.exp 2 * (Real.sqrt ((M : ℝ) * N) + (Q : ℝ) * Real.sqrt M +
              (Q : ℝ) * Real.sqrt N + (Q : ℝ)^2) * Real.log (x : ℝ) *
              (Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
                Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖^2)) +
            (10 * Real.exp 2 / Real.log 2) * (Real.sqrt ((M : ℝ) * N) + (Q : ℝ) * Real.sqrt M +
              (Q : ℝ) * Real.sqrt N + (Q : ℝ)^2) * Real.log (x : ℝ) *
              (Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
                Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖^2))
          = ((9/2) * Real.exp 2 + 10 * Real.exp 2 / Real.log 2) *
            ((Real.sqrt ((M : ℝ) * N) + (Q : ℝ) * Real.sqrt M +
              (Q : ℝ) * Real.sqrt N + (Q : ℝ)^2) * Real.log (x : ℝ) *
              (Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
                Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖^2))) := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right hconst hLKnn
    _ = 150 * (Real.sqrt ((M : ℝ) * N) + (Q : ℝ) * Real.sqrt M +
          (Q : ℝ) * Real.sqrt N + (Q : ℝ)^2) *
        Real.log x *
        Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖^2) *
        Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖^2) := by ring

end FinalAssembly

end PsiQ2
