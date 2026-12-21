/-
# Exception dominance, closed: the witness parameters and the explicit
power-log comparison

This module converts `chen_exception_dominance_open_item` from a named
blocker into a proved theorem. The witness is the literature-scale parameter
`z(x) = ⌊x^{1/10}⌋` (exact floor form: the natural floor of the real power,
documented here as the machine-convenient choice the spec permits), and the
comparison is proved by **explicit inequality chaining** — no asymptotic
machinery, no nonconstructive compactness argument — so that a threshold
`x₀(c)` is extractible in principle from the proof term. Its numerical value
is not optimised, per the spec.

## The mathematical content

The chain, for `x ≥ 1` and positive `c`:

1. `log x ≤ 30·x^{1/30}` — from `log u ≤ u - 1` at `u = x^{1/30}`, since
   `log x = 30·log(x^{1/30})` (`chen_log_le_thirty_rpow`).
2. `(log x)² ≤ 900·x^{1/15}` — squaring, with `(x^{1/30})² = x^{1/15}`
   (`chen_log_sq_le`).
3. For `x ≥ (2700/c + 2)^{30}`: `x^{1/30} ≥ 2700/c + 2`, hence
   `c·x^{1/10} = c·x^{1/15}·x^{1/30} ≥ x^{1/15}·(2700 + 2c) ≥ 2700·x^{1/15} + 2c`.
4. The floor satisfies `x^{1/10} - 2 < z(x) - 1`, so
   `3·(log x)² ≤ c·(x^{1/10} - 2) < c·(z(x) - 1)` strictly.
5. Cross-multiplied (`div_lt_div_iff₀`, both denominators positive):
   `(2x+1)·(log x)² ≤ 3x·(log x)² < c·x·(z(x) - 1)`, which is exactly the
   dominance comparison `(2x+1)/(z(x)-1) < c·x/(log x)²`.

Every step is a pointwise inequality at an explicit threshold; the
eventually-statements are assembled from the pointwise theorems by
`eventually_atTop.2` with the thresholds visible in the proof.

## Joint compatibility

The same witness satisfies the chain's other elementary constraints,
machine-checked here: `z(x) ≤ y(x)` pointwise at `y(x) = ⌊x^{19/60}⌋` (the
polytope witness of `chen_exponent_polytope_nonempty`, i.e. `ε = 1/60`, which
satisfies the strictness `1/60 < 1/30` of
`chen_literature_numerology_strict`), `z(x) → ∞`, `2 ≤ z(x)` eventually, and
the numerology `2x + 1 < z(x)·y(x)³` eventually — the power-log comparison is
not needed for the numerology, only the exponent sum `1/10 + 3·(19/60) =
63/60 > 1` against the linear growth of `2x + 1`.

## The end-to-end consumption

`chenWeightedSum_gt_exceptions_at_witness` instantiates the dominance at the
actual consumption site: it assembles a `ChenSieveOutputInput` whose
parameter-cluster fields (`zle`, `numerology`, `ztends`,
`exception_dominance`) are **all discharged by the theorems of this module** —
never hypothesised — through `dominance_of_open_item`, and applies
`weightedSum_gt_exceptions_of_sieveOutput`. The hypotheses that remain are
exactly the four analytic sieve-output estimates and the margin comparison:
the chain's conditional status is unchanged, and now visibly so — the
elementary numerology cluster is entirely closed.
-/

import PsiQ2.SophieGermain.LowerBound.ChenConsistency
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace PsiQ2

open Finset Filter Real

/-- **The witness truncation parameter** — the literature scale `z = x^{1/10}`
in the exact floor form this module uses throughout: the natural floor of the
real power `(x : ℝ)^{1/10}`. The floor form is the machine-convenient choice
the Brief-49 spec permits; the growth and dominance properties are proved
about exactly this function, never a substitute. -/
noncomputable def chenWitnessZ : ℕ → ℕ := fun x => ⌊(x : ℝ) ^ ((1 : ℝ) / 10)⌋₊

/-- **The witness switching parameter** — the literature scale
`y = x^{1/3-ε}` at `ε = 1/60`, i.e. `y = x^{19/60}`, in the same floor form.
`ε = 1/60` is the polytope witness machine-checked in
`chen_exponent_polytope_nonempty` and satisfies the strictness margin
`1/60 < 1/30` of `chen_literature_numerology_strict`. -/
noncomputable def chenWitnessY : ℕ → ℕ := fun x => ⌊(x : ℝ) ^ ((19 : ℝ) / 60)⌋₊

section floor_facts

/-- The floor upper bound, cast to the reals: `z(x) ≤ x^{1/10}`. -/
theorem chenWitnessZ_le (x : ℕ) :
    (chenWitnessZ x : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 10) :=
  Nat.floor_le (rpow_nonneg (Nat.cast_nonneg x) _)

/-- The floor lower bound, strict, cast to the reals:
`x^{1/10} < z(x) + 1`. -/
theorem chenWitnessZ_lt_succ (x : ℕ) :
    (x : ℝ) ^ ((1 : ℝ) / 10) < (chenWitnessZ x : ℝ) + 1 :=
  Nat.lt_floor_add_one _

/-- The floor lower bound, shifted: `x^{1/10} - 2 < z(x) - 1` — the form the
dominance chain consumes. -/
theorem chenWitnessZ_sub_two_lt (x : ℕ) :
    (x : ℝ) ^ ((1 : ℝ) / 10) - 2 < (chenWitnessZ x : ℝ) - 1 := by
  have h := chenWitnessZ_lt_succ x
  linarith

/-- The half-value lower bound: once `x^{1/10} ≥ 2`, the floor is at least
half the power — the form the numerology chain consumes. -/
theorem chenWitnessZ_half_le (x : ℕ) (hx : (2 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 10)) :
    (x : ℝ) ^ ((1 : ℝ) / 10) / 2 ≤ (chenWitnessZ x : ℝ) := by
  have h := chenWitnessZ_lt_succ x
  linarith

/-- The floor upper bound for `y`: `y(x) ≤ x^{19/60}`. -/
theorem chenWitnessY_le (x : ℕ) :
    (chenWitnessY x : ℝ) ≤ (x : ℝ) ^ ((19 : ℝ) / 60) :=
  Nat.floor_le (rpow_nonneg (Nat.cast_nonneg x) _)

/-- The half-value lower bound for `y`: once `x^{19/60} ≥ 2`, the floor is at
least half the power. -/
theorem chenWitnessY_half_le (x : ℕ) (hx : (2 : ℝ) ≤ (x : ℝ) ^ ((19 : ℝ) / 60)) :
    (x : ℝ) ^ ((19 : ℝ) / 60) / 2 ≤ (chenWitnessY x : ℝ) := by
  have h : (x : ℝ) ^ ((19 : ℝ) / 60) < (chenWitnessY x : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  linarith

end floor_facts

/-- **The parameter ordering, pointwise**: `z(x) ≤ y(x)` for every `x` —
the `zle` field of the chain's input structure, discharged. At `x = 0` both
powers vanish; for `x ≥ 1` the base exceeds `1` and the exponent comparison
`1/10 = 6/60 ≤ 19/60` transfers through the monotone floor. -/
theorem chenWitnessZ_le_Y (x : ℕ) : chenWitnessZ x ≤ chenWitnessY x := by
  apply Nat.floor_mono
  rcases Nat.eq_zero_or_pos x with hx0 | hxpos
  · subst hx0
    have h1 : ((0 : ℕ) : ℝ) = (0 : ℝ) := rfl
    rw [Nat.cast_zero, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
  · have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hxpos
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)

/-- **The truncation level grows**: `z(x) → ∞` along `atTop`. The proof is
explicit: at `x ≥ (b+1)^{10}` the power `x^{1/10}` exceeds `b+1`, so the
floor exceeds `b` — no compactness argument. -/
theorem chenWitnessZ_tendsto : Filter.Tendsto chenWitnessZ atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨(b + 1) ^ 10, fun a ha => ?_⟩
  have hpow : ((b + 1 : ℝ)) ≤ (a : ℝ) ^ ((1 : ℝ) / 10) := by
    have haR : (((b + 1) ^ 10 : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hcast : (((b + 1) ^ 10 : ℕ) : ℝ) = ((b + 1 : ℝ)) ^ 10 := by
      push_cast; ring
    rw [hcast] at haR
    -- `(b+1)^10)^{1/10} = b+1` by the rpow algebra
    have key : (((b + 1 : ℝ)) ^ 10) ^ ((1 : ℝ) / 10) = (b + 1 : ℝ) := by
      rw [← Real.rpow_natCast ((b + 1 : ℝ)) 10]
      have hnn : (0 : ℝ) ≤ (b + 1 : ℝ) := by positivity
      rw [← Real.rpow_mul hnn]
      norm_num
    have step := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (b + 1 : ℝ) ^ 10) haR
      (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 10)
    rw [key] at step
    exact step
  have hb_le : b + 1 ≤ chenWitnessZ a :=
    Nat.le_floor (by exact_mod_cast hpow)
  exact Nat.le_of_succ_le hb_le

/-- **The explicit power-log comparison** — the crux ingredient, in fully
explicit form: for `x ≥ 1`, `log x ≤ 30·x^{1/30}`. The proof is one line of
mathematics — `log x = 30·log(x^{1/30}) ≤ 30·(x^{1/30} - 1) ≤ 30·x^{1/30}` —
and contains no asymptotic machinery. The exponent `1/30` is chosen because
`2/30 = 1/15 < 1/10`, giving the strict power margin the dominance chain
consumes; any exponent in `(0, 1/20)` would serve, and the constant `30` is
the reciprocal. -/
theorem chen_log_le_thirty_rpow (x : ℝ) (hx : 1 ≤ x) :
    Real.log x ≤ 30 * x ^ ((1 : ℝ) / 30) := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hrpos : (0 : ℝ) < x ^ ((1 : ℝ) / 30) := Real.rpow_pos_of_pos hxpos _
  have h1 : Real.log (x ^ ((1 : ℝ) / 30)) ≤ x ^ ((1 : ℝ) / 30) - 1 :=
    Real.log_le_sub_one_of_pos hrpos
  have h2 : Real.log (x ^ ((1 : ℝ) / 30)) = ((1 : ℝ) / 30) * Real.log x :=
    Real.log_rpow hxpos _
  linarith

/-- **The squared comparison**: for `x ≥ 1`, `(log x)² ≤ 900·x^{1/15}` —
the explicit power-log bound in the form the dominance chain consumes. The
exponent arithmetic `(x^{1/30})² = x^{2/30} = x^{1/15}` is the rpow algebra
of `Real.rpow_mul`. -/
theorem chen_log_sq_le (x : ℝ) (hx : 1 ≤ x) :
    (Real.log x) ^ 2 ≤ 900 * x ^ ((1 : ℝ) / 15) := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hlog_nonneg : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hx
  have hbound := chen_log_le_thirty_rpow x hx
  have hrp_nonneg : (0 : ℝ) ≤ 30 * x ^ ((1 : ℝ) / 30) := by positivity
  have hsq : (Real.log x) ^ 2 ≤ (30 * x ^ ((1 : ℝ) / 30)) ^ 2 :=
    pow_le_pow_left₀ hlog_nonneg hbound 2
  have hexp : ((30 * x ^ ((1 : ℝ) / 30)) ^ 2) = 900 * ((x ^ ((1 : ℝ) / 30)) ^ 2) := by ring
  have hrw : (x ^ ((1 : ℝ) / 30) : ℝ) ^ 2 = x ^ ((1 : ℝ) / 15) := by
    have hexp : ((1 : ℝ) / 30) * 2 = (1 : ℝ) / 15 := by norm_num
    rw [← Real.rpow_two, ← Real.rpow_mul (le_of_lt hxpos), hexp]
  rw [hexp, hrw] at hsq
  exact hsq

section rpow_bridge

/-- **The root-extraction bridge**: from `a ^ n ≤ x` conclude `a ≤ x^{1/n}` —
the elementary fact used at every explicit threshold of this module. The
proof is the rpow algebra `x^{1/n} ≥ (a^n)^{1/n} = a^{n·(1/n)} = a`. -/
theorem le_rpow_one_div_of_pow_le {a x : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : 0 < n)
    (h : a ^ n ≤ x) : a ≤ x ^ ((1 : ℝ) / (n : ℝ)) := by
  have hnn : (0 : ℝ) ≤ a ^ n := pow_nonneg ha n
  have hexp : (0 : ℝ) ≤ (1 : ℝ) / (n : ℝ) := by positivity
  have step := Real.rpow_le_rpow hnn h hexp
  have key : (a ^ n : ℝ) ^ ((1 : ℝ) / (n : ℝ)) = a := by
    rw [← Real.rpow_natCast a n, ← Real.rpow_mul ha]
    have hne : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hn
    have hone : (n : ℝ) * ((1 : ℝ) / (n : ℝ)) = 1 := by field_simp
    rw [hone]
    exact Real.rpow_one a
  rw [key] at step
  exact step

/-- The strict variant: from `a ^ n < x` conclude `a < x^{1/n}`. -/
theorem lt_rpow_one_div_of_pow_lt {a x : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : 0 < n)
    (h : a ^ n < x) : a < x ^ ((1 : ℝ) / (n : ℝ)) := by
  have hnn : (0 : ℝ) ≤ a ^ n := pow_nonneg ha n
  have hexp : (0 : ℝ) < (1 : ℝ) / (n : ℝ) := by positivity
  have step := Real.rpow_lt_rpow hnn h hexp
  have key : (a ^ n : ℝ) ^ ((1 : ℝ) / (n : ℝ)) = a := by
    rw [← Real.rpow_natCast a n, ← Real.rpow_mul ha]
    have hne : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hn
    have hone : (n : ℝ) * ((1 : ℝ) / (n : ℝ)) = 1 := by field_simp
    rw [hone]
    exact Real.rpow_one a
  rw [key] at step
  exact step

end rpow_bridge

section dominance

/-- **The dominance comparison, pointwise at an explicit threshold** — the
machine-checked heart of the closure. For positive `c` and
`x ≥ (2700/c + 2)^{30}` (as reals), the exception ceiling of the witness
parameters is dominated by the `c`-multiple of the logarithmic scale. The
threshold is visible in the statement; the proof is the explicit chain of the
module header, with no asymptotic machinery anywhere. -/
theorem chenWitness_dominance_pointwise (c : ℝ) (hc : 0 < c) (x : ℕ)
    (hx : ((2700 / c + 2) ^ 30 : ℝ) ≤ (x : ℝ)) :
    (2 * (x : ℝ) + 1) / ((chenWitnessZ x : ℝ) - 1) <
      c * ((x : ℝ) / (Real.log x) ^ 2) := by
  -- the base positivity chain: the threshold forces `x ≥ 2`
  have hc2 : (0 : ℝ) < 2700 / c + 2 := by positivity
  have h2le : (2 : ℝ) ≤ 2700 / c + 2 := by
    have : (0 : ℝ) < 2700 / c := by positivity
    linarith
  have hx2 : (2 : ℝ) ≤ (x : ℝ) := by
    have h230 : (2 : ℝ) ^ 30 ≤ (2700 / c + 2) ^ 30 :=
      pow_le_pow_left₀ (by norm_num) h2le 30
    have heval : (2 : ℝ) ^ 30 = 1073741824 := by norm_num
    have : (2 : ℝ) ≤ (2 : ℝ) ^ 30 := by rw [heval]; norm_num
    linarith
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by linarith
  have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
  -- the root extraction: `x^{1/30} ≥ 2700/c + 2`
  have hr30 : (2700 / c + 2 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 30) :=
    le_rpow_one_div_of_pow_le (by positivity) (by norm_num) hx
  -- the rpow product chain: `c·x^{1/10} ≥ 2700·x^{1/15} + 2c`
  have hr15ge1 : (1 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 15) :=
    Real.one_le_rpow hx1 (by norm_num)
  have hr30c : 2700 + 2 * c ≤ c * ((x : ℝ) ^ ((1 : ℝ) / 30)) := by
    have hcne : c ≠ 0 := ne_of_gt hc
    have hceq : c * (2700 / c + 2) = 2700 + 2 * c := by field_simp
    have hmul := mul_le_mul_of_nonneg_left hr30 (le_of_lt hc)
    rw [hceq] at hmul
    exact hmul
  have hexp10 : (x : ℝ) ^ ((1 : ℝ) / 10) =
      (x : ℝ) ^ ((1 : ℝ) / 15) * (x : ℝ) ^ ((1 : ℝ) / 30) := by
    rw [← Real.rpow_add hxpos]
    norm_num
  have hmain : 2700 * (x : ℝ) ^ ((1 : ℝ) / 15) + 2 * c ≤
      c * ((x : ℝ) ^ ((1 : ℝ) / 10)) := by
    rw [hexp10]
    have h1 : c * ((x : ℝ) ^ ((1 : ℝ) / 15) * (x : ℝ) ^ ((1 : ℝ) / 30)) =
        (x : ℝ) ^ ((1 : ℝ) / 15) * (c * ((x : ℝ) ^ ((1 : ℝ) / 30))) := by ring
    rw [h1]
    have h2 : (x : ℝ) ^ ((1 : ℝ) / 15) * (c * ((x : ℝ) ^ ((1 : ℝ) / 30))) ≥
        (x : ℝ) ^ ((1 : ℝ) / 15) * (2700 + 2 * c) :=
      mul_le_mul_of_nonneg_left hr30c (by positivity)
    have h3 : (x : ℝ) ^ ((1 : ℝ) / 15) * (2700 + 2 * c) =
        2700 * (x : ℝ) ^ ((1 : ℝ) / 15) + 2 * c * ((x : ℝ) ^ ((1 : ℝ) / 15)) := by ring
    have h4 : 2 * c * ((x : ℝ) ^ ((1 : ℝ) / 15)) ≥ 2 * c * 1 :=
      mul_le_mul_of_nonneg_left hr15ge1 (by positivity)
    linarith
  -- the log comparison: `3·(log x)² ≤ 2700·x^{1/15}`
  have hlog := chen_log_sq_le (x : ℝ) hx1
  have h3log : 3 * (Real.log x) ^ 2 ≤ 2700 * (x : ℝ) ^ ((1 : ℝ) / 15) := by linarith
  -- the floor comparison and the strict step
  have hfloor := chenWitnessZ_sub_two_lt x
  have hstrict : c * ((x : ℝ) ^ ((1 : ℝ) / 10)) - 2 * c <
      c * ((chenWitnessZ x : ℝ) - 1) := by
    have h5 : (x : ℝ) ^ ((1 : ℝ) / 10) - 2 < (chenWitnessZ x : ℝ) - 1 := hfloor
    have h6 : c * ((x : ℝ) ^ ((1 : ℝ) / 10) - 2) < c * ((chenWitnessZ x : ℝ) - 1) :=
      mul_lt_mul_of_pos_left h5 hc
    ring_nf at h6 ⊢
    linarith
  have hchain : 3 * (Real.log x) ^ 2 < c * ((chenWitnessZ x : ℝ) - 1) := by
    linarith
  -- the denominator positivity
  have hr10ge : (x : ℝ) ^ ((1 : ℝ) / 30) ≤ (x : ℝ) ^ ((1 : ℝ) / 10) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hden : (0 : ℝ) < (chenWitnessZ x : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 10) := by
      have h8 : (2 : ℝ) ≤ 2700 / c + 2 := h2le
      linarith
    linarith
  have hlogpos : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
  have hlogsq : (0 : ℝ) < (Real.log x) ^ 2 := by positivity
  -- the final cross-multiplied assembly
  have hxge1 : (2 * (x : ℝ) + 1) ≤ 3 * (x : ℝ) := by linarith
  have hmul : (2 * (x : ℝ) + 1) * (Real.log x) ^ 2 ≤ 3 * (x : ℝ) * (Real.log x) ^ 2 :=
    mul_le_mul_of_nonneg_right hxge1 (by positivity)
  have h9 : (x : ℝ) * (3 * (Real.log x) ^ 2) <
      (x : ℝ) * (c * ((chenWitnessZ x : ℝ) - 1)) :=
    mul_lt_mul_of_pos_left hchain hxpos
  have h10a : 3 * (x : ℝ) * (Real.log x) ^ 2 = (x : ℝ) * (3 * (Real.log x) ^ 2) := by ring
  have h10b : (c * (x : ℝ)) * ((chenWitnessZ x : ℝ) - 1) =
      (x : ℝ) * (c * ((chenWitnessZ x : ℝ) - 1)) := by ring
  have h10 : 3 * (x : ℝ) * (Real.log x) ^ 2 <
      (c * (x : ℝ)) * ((chenWitnessZ x : ℝ) - 1) := by
    rw [h10a, h10b]; exact h9
  have hdiv : (2 * (x : ℝ) + 1) * (Real.log x) ^ 2 <
      (c * (x : ℝ)) * ((chenWitnessZ x : ℝ) - 1) :=
    lt_of_le_of_lt hmul h10
  rw [← mul_div_assoc]
  exact (div_lt_div_iff₀ hden hlogsq).mpr hdiv

end dominance

section assembly

/-- **The dominance comparison, eventually form**: for every positive `c`,
eventually `(2x+1)/(z(x)−1) < c·x/(log x)²` at the witness parameters. The
eventually-proof is built from the pointwise theorem by `eventually_atTop.2`
with the explicit threshold `⌊(2700/c + 2)^{30}⌋₊ + 1` visible in the proof —
extractible in principle, exactly as the spec requires. -/
theorem chenWitness_dominance_eventually (c : ℝ) (hc : 0 < c) :
    ∀ᶠ x : ℕ in atTop,
      (2 * (x : ℝ) + 1) / ((chenWitnessZ x : ℝ) - 1) <
        c * ((x : ℝ) / (Real.log x) ^ 2) := by
  apply eventually_atTop.2
  refine ⟨⌊(2700 / c + 2) ^ 30⌋₊ + 1, fun x hx => ?_⟩
  have hlt : (2700 / c + 2) ^ 30 < (⌊(2700 / c + 2) ^ 30⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hxR : ((⌊(2700 / c + 2) ^ 30⌋₊ + 1 : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hxge : ((2700 / c + 2) ^ 30 : ℝ) ≤ (x : ℝ) := by
    have hcast : ((⌊(2700 / c + 2) ^ 30⌋₊ + 1 : ℕ) : ℝ) =
        (⌊(2700 / c + 2) ^ 30⌋₊ : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hxR
    linarith
  exact chenWitness_dominance_pointwise c hc x hxge

/-- **The closed blocker** — the theorem this module exists for:
`chen_exception_dominance_open_item` is **proved**, with the literature-scale
witness `z(x) = ⌊x^{1/10}⌋` exhibited in the first component. The dominance
comparison holds for every positive constant, by explicit inequality chaining
with extractible thresholds. This is the machine-checked exhibit the
consistency audit deferred; the map's blocker reference is updated
accordingly. -/
theorem chen_exception_dominance_witnessed : chen_exception_dominance_open_item :=
  ⟨chenWitnessZ, chenWitnessZ_tendsto, chenWitness_dominance_eventually⟩

/-- **The numerology, pointwise at the explicit threshold**: for
`x > 48^{20}`, the witness parameters satisfy `2x + 1 < z(x)·y(x)³` — the
constraint that makes the weight of a non-exceptional value vanish unless it
is a `P₂`. The chain: `z(x) ≥ x^{1/10}/2` and `y(x) ≥ x^{19/60}/2` (the
half-value floor bounds), so `z·y³ ≥ x^{1/10}·x^{3·19/60}/16 = x^{63/60}/16`,
and `x^{63/60}/16 = x·x^{1/20}/16 > x·48/16 = 3x ≥ 2x + 1` — the exponent sum
`1/10 + 3·(19/60) = 63/60 > 1` of `chen_exponent_polytope_nonempty` doing the
work, with no logarithmic comparison needed anywhere. -/
theorem chenWitness_numerology_pointwise (x : ℕ) (hx : 48 ^ 20 < x) :
    2 * x + 1 < chenWitnessZ x * (chenWitnessY x) ^ 3 := by
  -- positivity and the root extraction `x^{1/20} > 48`
  have hxnat : (1 : ℕ) ≤ x := by
    have hpos : 0 < 48 ^ 20 := by positivity
    omega
  have hxR : ((48 : ℝ) ^ 20) < (x : ℝ) := by
    have h1 : (((48 ^ 20 : ℕ)) : ℝ) < (x : ℝ) := by exact_mod_cast hx
    have h2 : (((48 ^ 20 : ℕ)) : ℝ) = (48 : ℝ) ^ 20 := by push_cast; ring
    rw [h2] at h1
    exact h1
  have hr20 : (48 : ℝ) < (x : ℝ) ^ ((1 : ℝ) / 20) :=
    lt_rpow_one_div_of_pow_lt (by norm_num) (by norm_num) hxR
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hxnat
  have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
  -- the power comparisons for the half-bounds
  have hr10ge20 : (x : ℝ) ^ ((1 : ℝ) / 20) ≤ (x : ℝ) ^ ((1 : ℝ) / 10) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hr10 : (2 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 10) := by linarith
  have hr1960ge : (x : ℝ) ^ ((1 : ℝ) / 10) ≤ (x : ℝ) ^ ((19 : ℝ) / 60) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hr1960 : (2 : ℝ) ≤ (x : ℝ) ^ ((19 : ℝ) / 60) := by linarith
  -- the half-value floor bounds
  have hz := chenWitnessZ_half_le x hr10
  have hy := chenWitnessY_half_le x hr1960
  -- the product lower bound, in the reals
  have hy3 : ((x : ℝ) ^ ((19 : ℝ) / 60) / 2) ^ 3 ≤ (chenWitnessY x : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hy 3
  have hz0 : (0 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 10) / 2 := by positivity
  have hprod : ((x : ℝ) ^ ((1 : ℝ) / 10) / 2) * ((x : ℝ) ^ ((19 : ℝ) / 60) / 2) ^ 3 ≤
      (chenWitnessZ x : ℝ) * (chenWitnessY x : ℝ) ^ 3 :=
    mul_le_mul hz hy3 (by positivity) (Nat.cast_nonneg _)
  -- the power algebra: the product is `x^{63/60}/16`
  have hcube : ((x : ℝ) ^ ((19 : ℝ) / 60)) ^ 3 = (x : ℝ) ^ ((57 : ℝ) / 60) := by
    have hexp : ((19 : ℝ) / 60) * ((3 : ℕ) : ℝ) = (57 : ℝ) / 60 := by push_cast; norm_num
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg x) ((19 : ℝ) / 60) 3, hexp]
  have hsum : (x : ℝ) ^ ((1 : ℝ) / 10) * (x : ℝ) ^ ((57 : ℝ) / 60) =
      (x : ℝ) ^ ((63 : ℝ) / 60) := by
    rw [← Real.rpow_add hxpos]
    norm_num
  have halg : ((x : ℝ) ^ ((1 : ℝ) / 10) / 2) * ((x : ℝ) ^ ((19 : ℝ) / 60) / 2) ^ 3 =
      (x : ℝ) ^ ((63 : ℝ) / 60) / 16 := by
    calc (x : ℝ) ^ ((1 : ℝ) / 10) / 2 * ((x : ℝ) ^ ((19 : ℝ) / 60) / 2) ^ 3
        = ((x : ℝ) ^ ((1 : ℝ) / 10) * ((x : ℝ) ^ ((19 : ℝ) / 60)) ^ 3) / 16 := by ring
      _ = ((x : ℝ) ^ ((1 : ℝ) / 10) * (x : ℝ) ^ ((57 : ℝ) / 60)) / 16 := by rw [hcube]
      _ = (x : ℝ) ^ ((63 : ℝ) / 60) / 16 := by rw [hsum]
  -- the growth step: `x^{63/60}/16 > 3x`
  have hsplit : (x : ℝ) ^ ((63 : ℝ) / 60) = (x : ℝ) ^ ((1 : ℝ) / 20) * (x : ℝ) := by
    have hexp2 : (1 : ℝ) / 20 + 1 = (63 : ℝ) / 60 := by norm_num
    rw [← hexp2, Real.rpow_add hxpos, Real.rpow_one]
  have hgrow48 : 48 * (x : ℝ) < (x : ℝ) ^ ((63 : ℝ) / 60) := by
    rw [hsplit]
    exact mul_lt_mul_of_pos_right hr20 hxpos
  have hgrow : 3 * (x : ℝ) < (x : ℝ) ^ ((63 : ℝ) / 60) / 16 := by
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 16)]
    have h48e : 3 * (x : ℝ) * 16 = 48 * (x : ℝ) := by ring
    rw [h48e]
    exact hgrow48
  -- the assembly: `2x + 1 ≤ 3x < x^{63/60}/16 ≤ z·y³`, cast back to ℕ
  have h2x : (2 * (x : ℝ) + 1) ≤ 3 * (x : ℝ) := by linarith
  have hfinal : (2 * (x : ℝ) + 1) < (chenWitnessZ x : ℝ) * (chenWitnessY x : ℝ) ^ 3 := by
    rw [← halg] at hgrow
    linarith
  exact_mod_cast hfinal

/-- **The numerology, eventually form** — the `numerology` field of the
chain's input structure, discharged at the witness parameters. The threshold
`48^{20} + 1` is explicit in the proof. -/
theorem chenWitness_numerology_eventually :
    ∀ᶠ x : ℕ in atTop, 2 * x + 1 < chenWitnessZ x * (chenWitnessY x) ^ 3 := by
  apply eventually_atTop.2
  exact ⟨48 ^ 20 + 1, fun x hx => chenWitness_numerology_pointwise x (by omega)⟩

/-- **`z(x) ≥ 2` eventually** — the joint-compatibility constraint, immediate
from the growth. -/
theorem chenWitness_two_le_eventually :
    ∀ᶠ x : ℕ in atTop, 2 ≤ chenWitnessZ x :=
  chenWitnessZ_tendsto.eventually_ge_atTop 2

/-- **The end-to-end consumption** — the dominance comparison instantiated at
the actual consumption site, machine-checked end to end. The hypotheses are
exactly the four analytic sieve-output estimates and the margin comparison;
every numerology field of the assembled `ChenSieveOutputInput` — the
parameter ordering, the numerology, the growth, **and the exception-dominance
constraint itself** — is discharged by the theorems of this module through
`dominance_of_open_item`, never hypothesised. The conclusion is the strict
comparison of `weightedSum_gt_exceptions_of_sieveOutput`, so the chain from
the dominance theorem to the consumption site is complete. The conditional
status of the chain is unchanged and visible: what remains is exactly the
analytic input. -/
theorem chenWeightedSum_gt_exceptions_at_witness
    (c₁ c₂ c₃ c₄ : ℝ) (hmargin : 0 < 2 * c₁ - c₂ - c₃ - 2 * c₄)
    (hmain : ∀ᶠ x : ℕ in atTop,
      c₁ * ((x : ℝ) / (Real.log x) ^ 2) ≤ (chenMainSiftedCount x (chenWitnessZ x) : ℝ))
    (hsmall : ∀ᶠ x : ℕ in atTop,
      (chenSmallPrimeCorrection x (chenWitnessZ x) (chenWitnessY x) : ℝ) ≤
        c₂ * ((x : ℝ) / (Real.log x) ^ 2))
    (htriS : ∀ᶠ x : ℕ in atTop,
      (chenTriplesSmallCorrection x (chenWitnessZ x) (chenWitnessY x) : ℝ) ≤
        c₃ * ((x : ℝ) / (Real.log x) ^ 2))
    (htriL : ∀ᶠ x : ℕ in atTop,
      (chenTriplesLargeCorrection x (chenWitnessZ x) (chenWitnessY x) : ℝ) ≤
        c₄ * ((x : ℝ) / (Real.log x) ^ 2)) :
    ∀ᶠ x : ℕ in atTop,
      ((chenExceptions x (chenWitnessZ x) (chenWitnessY x)).card : ℝ) <
        chenWeightedSum x (chenWitnessZ x) (chenWitnessY x) := by
  have hexc : ∀ᶠ x : ℕ in atTop,
      (2 * (x : ℝ) + 1) / ((chenWitnessZ x : ℝ) - 1) <
        (2 * c₁ - c₂ - c₃ - 2 * c₄) / 2 * ((x : ℝ) / (Real.log x) ^ 2) :=
    dominance_of_open_item chenWitnessZ chenWitnessZ_tendsto
      chenWitness_dominance_eventually c₁ c₂ c₃ c₄ hmargin
  exact weightedSum_gt_exceptions_of_sieveOutput
    ⟨chenWitnessZ, chenWitnessY, chenWitnessZ_le_Y, chenWitness_numerology_eventually,
      chenWitnessZ_tendsto, c₁, c₂, c₃, c₄, hmargin, hmain, hsmall, htriS, htriL, hexc⟩

end assembly

end PsiQ2
