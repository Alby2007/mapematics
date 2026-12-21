/-
Copyright (c) 2026 Albert Zeyer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PsiQ2.SophieGermain.LowerBound.BrunMainTerm
import PsiQ2.SophieGermain.AlmostPrime

/-!
# The endpoint: Brun's lower bound for Sophie Germain survivors

Workstream 5 of Brief 45, second half (`docs/sg_brun_sieve.md` §2.4 items 3–5):
the parameter assembly and the unconditional endpoint — the project's first
positive lower-bound result.

## Main declarations

* `card_brunTruncSet_le_pow`, `sgBrunRemSum_le`: the explicit remainder bound.
* `sgBrunSieveLevel`: the classical sieve level `z(x) = ⌊x^{1/(128·log log x)}⌋`.
* `sgBrunTruncLevel`: the truncation level `t(z)`, odd by construction.
* `sg_brun_lower_bound`: the endpoint theorem.

## The exponent

The rate is `x·(log log x)^16/(log x)^16`, not the literature's exponent-2
form. The exponent is forced by the constant `8` in the project's explicit
prime-reciprocal input `primeReciprocalSum_le_eight_log_log_add_twenty`:
the product lower bound is limited by `2·Σ 1/p ≤ 16·log log z + O(1)`, and no
argument within the brief can do better — the correct-order exponent requires
Mertens' second theorem at the correct constant, which is genuinely absent
from the pinned mathlib. See `docs/sg_brun_sieve.md` §2.4.
-/

open Finset Real Nat ArithmeticFunction Filter
open scoped Topology

namespace PsiQ2

/-- The number of truncation-layer subsets is at most `z^t`: the subset-product
map injects them into the positive integers up to `z^t` — distinct squarefree
products by unique factorization, each small because the subset is short and
its primes are bounded. This is the remainder counting input. -/
theorem card_brunTruncSet_le_pow (z t : ℕ) (hz : 1 ≤ z) :
    (brunTruncSet z t).card ≤ z ^ t := by
  classical
  have hinj : Set.InjOn (fun s : Finset ℕ => ∏ p ∈ s, p) ↑(brunTruncSet z t) := by
    intro s₁ hs₁ s₂ hs₂ heq
    simp only [Finset.mem_coe] at hs₁ hs₂
    have hp1 := primeFactors_prod_primes (allPrime_of_mem_brunTruncSet hs₁)
    have hp2 := primeFactors_prod_primes (allPrime_of_mem_brunTruncSet hs₂)
    calc s₁ = (∏ p ∈ s₁, p).primeFactors := hp1.symm
      _ = (∏ p ∈ s₂, p).primeFactors := congrArg Nat.primeFactors heq
      _ = s₂ := hp2
  have himg : (brunTruncSet z t).image (fun s => ∏ p ∈ s, p) ⊆ Finset.Icc 1 (z ^ t) := by
    intro m hm
    rw [mem_image] at hm
    rcases hm with ⟨s, hs, rfl⟩
    have hP := allPrime_of_mem_brunTruncSet hs
    have hzb := le_of_mem_of_mem_brunTruncSet hs
    have hc := card_le_of_mem_brunTruncSet hs
    have hpow : (∏ p ∈ s, p) ≤ z ^ s.card := prod_primes_le_pow hzb
    have hpos : 0 < ∏ p ∈ s, p :=
      Finset.prod_pos fun p hp => (hP p hp).pos
    exact Finset.mem_Icc.mpr ⟨hpos, hpow.trans (Nat.pow_le_pow_right hz hc)⟩
  calc (brunTruncSet z t).card
      = ((brunTruncSet z t).image fun s => ∏ p ∈ s, p).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc 1 (z ^ t)).card := Finset.card_le_card himg
    _ = z ^ t := by simp [Nat.card_Icc]

/-- The remainder aggregate is at most `(2z)^t` — the crude but sufficient
explicit remainder bound of the pure sieve. -/
theorem sgBrunRemSum_le (z t : ℕ) (hz : 1 ≤ z) :
    sgBrunRemSum z t ≤ (2 * z : ℝ) ^ t := by
  unfold sgBrunRemSum
  calc ∑ s ∈ brunTruncSet z t, (2 : ℝ) ^ s.card
      ≤ ∑ s ∈ brunTruncSet z t, (2 : ℝ) ^ t := by
        refine Finset.sum_le_sum fun s hs => ?_
        exact pow_le_pow_right₀ (by norm_num) (card_le_of_mem_brunTruncSet hs)
    _ = (brunTruncSet z t).card * (2 : ℝ) ^ t := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (z ^ t : ℕ) * (2 : ℝ) ^ t := by
        have h := card_brunTruncSet_le_pow z t hz
        have hcast : ((brunTruncSet z t).card : ℝ) ≤ (z ^ t : ℕ) := by exact_mod_cast h
        exact mul_le_mul_of_nonneg_right hcast (by positivity)
    _ = (2 * z : ℝ) ^ t := by
        rw [mul_pow]
        push_cast
        ring

/-- **The truncation level**: `t(z) = 2·(40·⌊log log z⌋ + 150) + 1`, odd by
construction. The constant `80` on `log log z` is what the Rankin tail needs
against the crude product lower bound; the additive constant `150` is what
makes the tail constraint need no lower bound on `log log z` at all beyond
nonnegativity — it absorbs the explicit error terms. -/
noncomputable def sgBrunTruncLevel (z : ℕ) : ℕ :=
  2 * (40 * ⌊Real.log (Real.log z)⌋₊ + 150) + 1

/-- **The sieve level**: `z(x) = ⌊exp(log x / (320·log log x))⌋` — the classical
Brun sieve level `x^{1/(320·log log x)}`. The constant `320` is what the
remainder constraint needs against the truncation level's `80`: the leading
coefficient is `2·80/320 = 1/2`, leaving half of `log x` as margin for the
lower-order terms. -/
noncomputable def sgBrunSieveLevel (x : ℕ) : ℕ :=
  ⌊Real.exp (Real.log x / (320 * Real.log (Real.log x)))⌋₊

/-- The truncation level is odd — the admissible direction of Brun's pure
sieve. -/
theorem sgBrunTruncLevel_odd (z : ℕ) : Odd (sgBrunTruncLevel z) :=
  ⟨40 * ⌊Real.log (Real.log z)⌋₊ + 150, by unfold sgBrunTruncLevel; ring⟩

/-- Upper control of the truncation level: `t + 1 ≤ 80·log log z + 302` for
`z ≥ 3` (where `log log z ≥ 0`). -/
theorem sgBrunTruncLevel_add_one_le (z : ℕ) (hz : 3 ≤ z) :
    (sgBrunTruncLevel z + 1 : ℝ) ≤ 80 * Real.log (Real.log z) + 302 := by
  have hll : (0 : ℝ) ≤ Real.log (Real.log z) := by
    apply Real.log_nonneg
    have h1 : (1 : ℝ) < Real.log 3 := by
      have := Real.log_three_gt_d9
      linarith
    exact h1.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hz))
  have hfloor : (⌊Real.log (Real.log z)⌋₊ : ℝ) ≤ Real.log (Real.log z) :=
    Nat.floor_le hll
  unfold sgBrunTruncLevel
  push_cast
  linarith

/-- Lower control of the truncation level: `t + 1 ≥ 80·log log z + 222`. -/
theorem sgBrunTruncLevel_add_one_ge (z : ℕ) :
    80 * Real.log (Real.log z) + 222 ≤ (sgBrunTruncLevel z + 1 : ℝ) := by
  have hfloor : Real.log (Real.log z) - 1 ≤ (⌊Real.log (Real.log z)⌋₊ : ℝ) := by
    have h := Nat.sub_one_lt_floor (Real.log (Real.log z))
    linarith
  unfold sgBrunTruncLevel
  push_cast
  linarith

/-- The exponential form of the power `3^{t+1}` — the conversion used in both
constraints. -/
theorem three_pow_eq_exp (t : ℕ) :
    (3 : ℝ) ^ (t + 1) = Real.exp ((t + 1 : ℕ) * Real.log 3) := by
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]

/-- **The exact conditional assembly** (`docs/sg_brun_sieve.md` §2.4 item 3):
if an odd truncation level `t` satisfies the two explicit constraints — the
tail constraint and the remainder constraint, both checkable real arithmetic —
then the survivor count is at least `x·V(z)/4`. The asymptotic content is
entirely in verifying the constraints at the eventual parameters, which the
next layer does. -/
theorem sgSurvivorCount_ge_quarter_eulerProduct (x z t : ℕ) (hz : 3 ≤ z) (ht : Odd t)
    (htail : 64 * Real.log (Real.log z) + 176 + Real.log 2 + Real.log 3 ≤
      (t + 1 : ℝ) * Real.log 3)
    (hrem : Real.log 4 + (t : ℝ) * Real.log (2 * z) +
        16 * Real.log (Real.log z) + 56 + Real.log 3 ≤ Real.log x) :
    (sgSurvivorCount x z : ℝ) ≥
      (x : ℝ) * sgEulerProduct z / 4 := by
  have hmachine := sgSurvivorCount_ge_main_sub_rem x z t ht
  have hdecomp := sgBrunMainTerm_eq_eulerProduct_sub_tail z t
  have htailbd := abs_sgBrunTail_le_exp_div_pow hz t
  have hV := sgEulerProduct_ge_exp_neg hz
  have hVpos := sgEulerProduct_pos z
  have hrembd := sgBrunRemSum_le z t (by omega)
  -- the tail is at most V/2
  have htailhalf : |sgBrunTail z t| ≤ sgEulerProduct z / 2 := by
    have e1 : (3 : ℝ) ^ (t + 1) = Real.exp ((t + 1 : ℕ) * Real.log 3) := three_pow_eq_exp t
    have e2 : Real.exp (48 * Real.log (Real.log z) + 120) * 2 ≤
        sgEulerProduct z * 3 ^ (t + 1) := by
      have h2e : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      have e2a : Real.exp (48 * Real.log (Real.log z) + 120) * 2 ≤
          Real.exp (-(16 * Real.log (Real.log z) + 56 + Real.log 3)) * 3 ^ (t + 1) := by
        rw [mul_comm, e1, h2e, ← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hcast : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        linarith [htail]
      exact e2a.trans (mul_le_mul_of_nonneg_right hV (by positivity))
    have e3 : Real.exp (48 * Real.log (Real.log z) + 120) / 3 ^ (t + 1) ≤
        sgEulerProduct z / 2 := by
      rw [div_le_iff₀ (by positivity : (0:ℝ) < 3 ^ (t + 1)), div_mul_eq_mul_div,
        le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
      exact e2
    exact htailbd.trans e3
  -- the main term is at least V/2
  have hmain : sgEulerProduct z / 2 ≤ sgBrunMainTerm z t := by
    rw [hdecomp]
    have h := abs_le.mp htailhalf
    linarith [h.1]
  -- the remainder is at most xV/4
  have hremquarter : sgBrunRemSum z t ≤ (x : ℝ) * sgEulerProduct z / 4 := by
    refine hrembd.trans ?_
    have hxpos : (0 : ℝ) < x := by
      by_contra hcon
      push Not at hcon
      have hx0 : (x : ℝ) = 0 := le_antisymm hcon (Nat.cast_nonneg x)
      have hpos4 : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
      have hzpos : (0 : ℝ) < Real.log (2 * z) := by
        apply Real.log_pos
        have hzr : (3 : ℝ) ≤ z := by exact_mod_cast hz
        linarith
      have hllnn : (0 : ℝ) ≤ Real.log (Real.log z) := by
        apply Real.log_nonneg
        have h1 : (1 : ℝ) < Real.log 3 := by
          have hd := Real.log_three_gt_d9
          linarith
        exact h1.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hz))
      have hlog3nn : (0 : ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      have htnn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
      have hrem' : Real.log 4 + (t : ℝ) * Real.log (2 * z) +
          16 * Real.log (Real.log z) + 56 + Real.log 3 ≤ Real.log x := hrem
      rw [show Real.log x = 0 from by simp [hx0]] at hrem'
      nlinarith [mul_nonneg htnn hzpos.le]
    have hkey : 4 * (2 * z : ℝ) ^ t ≤ x * sgEulerProduct z := by
      have h2z : (0 : ℝ) < 2 * z := by
        have hzr : (3 : ℝ) ≤ z := by exact_mod_cast hz
        positivity
      have hstep1 : 4 * (2 * z : ℝ) ^ t ≤
          x * Real.exp (-(16 * Real.log (Real.log z) + 56 + Real.log 3)) := by
        have e_lhs : 4 * (2 * z : ℝ) ^ t =
            Real.exp (Real.log 4 + (t : ℝ) * Real.log (2 * z)) := by
          rw [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 4)]
          congr 1
          have h1 : Real.exp ((t : ℝ) * Real.log (2 * z)) = (Real.exp (Real.log (2 * z))) ^ t := by
            rw [← Real.exp_nat_mul]
          rw [Real.exp_log h2z] at h1
          exact h1.symm
        have e_rhs : x * Real.exp (-(16 * Real.log (Real.log z) + 56 + Real.log 3)) =
            Real.exp (Real.log x + -(16 * Real.log (Real.log z) + 56 + Real.log 3)) := by
          rw [Real.exp_add, Real.exp_log hxpos]
        rw [e_lhs, e_rhs]
        apply Real.exp_le_exp.mpr
        linarith [hrem]
      exact hstep1.trans (mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg x))
    calc (2 * z : ℝ) ^ t
        = 4 * (2 * z : ℝ) ^ t / 4 := by ring
      _ ≤ (x * sgEulerProduct z) / 4 :=
          div_le_div_of_nonneg_right hkey (by norm_num)
      _ = (x : ℝ) * sgEulerProduct z / 4 := rfl
  have hxM : (x : ℝ) * (sgEulerProduct z / 2) ≤ (x : ℝ) * sgBrunMainTerm z t :=
    mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg x)
  linarith [hmachine, hxM, hremquarter]

/-! ## The analytic layer: explicit comparisons and the parameter sandwich

Everything is elementary: the only analytic input is the one-sided exponential
comparison `exp y ≥ (y/2+1)²`, which replaces all use of little-o machinery.
Every constant is explicit, so the final threshold is in principle computable —
though astronomically large and never evaluated. -/

/-- The exponential-quadratic comparison: `exp y ≥ (y/2+1)²` for `y ≥ 0`. This
is the elementary fact driving every eventual domination in the endpoint. -/
theorem sq_half_add_one_le_exp (y : ℝ) (hy : 0 ≤ y) : (y / 2 + 1) ^ 2 ≤ Real.exp y := by
  have h1 : y / 2 + 1 ≤ Real.exp (y / 2) := add_one_le_exp (y / 2)
  have hpos : (0 : ℝ) ≤ y / 2 + 1 := by linarith
  have hsq : (y / 2 + 1) ^ 2 ≤ (Real.exp (y / 2)) ^ 2 := pow_le_pow_left₀ hpos h1 2
  have hexp : (Real.exp (y / 2)) ^ 2 = Real.exp y := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  exact hsq.trans_eq hexp

/-- `log 2 < 1`, crudely — from `2 < e`. -/
theorem log_two_lt_one : Real.log 2 < 1 := by
  have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc Real.log 2 < Real.log (Real.exp 1) :=
        Real.log_lt_log (by norm_num) h2e
    _ = 1 := Real.log_exp 1

/-- `7 ≤ e²`, crudely. -/
theorem seven_le_exp_two : (7 : ℝ) ≤ Real.exp 2 := by
  have h1 := Real.exp_one_gt_d9
  have hsq : (2.7182818283 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) h1.le 2
  have hexp2 : (Real.exp 1) ^ 2 = Real.exp 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hnum : (7 : ℝ) ≤ (2.7182818283 : ℝ) ^ 2 := by norm_num
  linarith

/-- `log 3 < 2`, crudely — from `3 < e²`. -/
theorem log_three_lt_two : Real.log 3 < 2 := by
  have he2 : (3 : ℝ) < Real.exp 2 := by linarith [seven_le_exp_two]
  calc Real.log 3 < Real.log (Real.exp 2) :=
        Real.log_lt_log (by norm_num) he2
    _ = 2 := Real.log_exp 2

/-- The exponent `W` in the sieve level: `W = log x / (320·log log x)`. -/
noncomputable def sgBrunExponent (x : ℕ) : ℝ :=
  Real.log x / (320 * Real.log (Real.log x))

/-- At `log log x ≥ 2560` the base facts about `x` as a real: positivity of the
iterated logarithms. -/
theorem brun_log_pos_of_large (x : ℕ) (hx : 2560 ≤ Real.log (Real.log x)) :
    (0 : ℝ) < Real.log x ∧ (0 : ℝ) < Real.log (Real.log x) := by
  have hx2 : 2 ≤ x := by
    by_contra hcon
    push Not at hcon
    have hxle : x ≤ 1 := by omega
    interval_cases x <;> norm_num at hx
  have h1 : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
  exact ⟨Real.log_pos h1, by linarith⟩

/-- The key exact cancellation: `log x = exp(log log x) ≥ (log log x)²/4`. -/
theorem brun_log_ge_quarter_sq (x : ℕ) (hx : 2560 ≤ Real.log (Real.log x)) :
    (Real.log (Real.log x)) ^ 2 / 4 ≤ Real.log x := by
  have ⟨hpos, hnn⟩ := brun_log_pos_of_large x hx
  have hexp := sq_half_add_one_le_exp (Real.log (Real.log x)) hnn.le
  rw [Real.exp_log hpos] at hexp
  nlinarith

/-- The exponent is large: `W ≥ llx/1280 ≥ 2` at `llx ≥ 2560`. -/
theorem sgBrunExponent_ge_two (x : ℕ) (hx : 2560 ≤ Real.log (Real.log x)) :
    2 ≤ sgBrunExponent x := by
  have ⟨hpos, hnn⟩ := brun_log_pos_of_large x hx
  have hsq := brun_log_ge_quarter_sq x hx
  have hW : sgBrunExponent x = Real.log x / (320 * Real.log (Real.log x)) := rfl
  have key : Real.log (Real.log x) / 1280 ≤ Real.log x / (320 * Real.log (Real.log x)) := by
    have h1 : (Real.log (Real.log x)) ^ 2 / 4 / (320 * Real.log (Real.log x)) ≤
        Real.log x / (320 * Real.log (Real.log x)) := by
      apply div_le_div_of_nonneg_right hsq (by positivity)
    have h2 : (Real.log (Real.log x)) ^ 2 / 4 / (320 * Real.log (Real.log x)) =
        Real.log (Real.log x) / 1280 := by
      field_simp
      ring
    rw [h2] at h1
    exact h1
  have h3 : (2 : ℝ) ≤ Real.log (Real.log x) / 1280 := by linarith
  exact h3.trans (hW ▸ key)

/-- The sieve-level upper bound: `z ≤ exp W` — immediate from the floor. -/
theorem sieveLevel_le_exp (x : ℕ) :
    (sgBrunSieveLevel x : ℝ) ≤ Real.exp (sgBrunExponent x) := by
  unfold sgBrunSieveLevel sgBrunExponent
  exact Nat.floor_le (Real.exp_pos _).le

/-- The sieve-level lower bound: `exp W / 2 ≤ z` at `llx ≥ 2560`. -/
theorem half_exp_le_sieveLevel (x : ℕ) (hx : 2560 ≤ Real.log (Real.log x)) :
    Real.exp (sgBrunExponent x) / 2 ≤ (sgBrunSieveLevel x : ℝ) := by
  have hW := sgBrunExponent_ge_two x hx
  have hexp2 : (2 : ℝ) ≤ Real.exp (sgBrunExponent x) := by
    have h : Real.exp 1 ≤ Real.exp (sgBrunExponent x) := Real.exp_le_exp.mpr (by linarith)
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    linarith
  have hfloor : Real.exp (sgBrunExponent x) - 1 ≤ (⌊Real.exp (sgBrunExponent x)⌋₊ : ℝ) := by
    have h := Nat.sub_one_lt_floor (Real.exp (sgBrunExponent x))
    linarith
  unfold sgBrunSieveLevel
  have hhalf : Real.exp (sgBrunExponent x) / 2 ≤ Real.exp (sgBrunExponent x) - 1 := by
    linarith
  exact hhalf.trans hfloor

/-- The sieve level is at least 3 eventually. -/
theorem three_le_sieveLevel (x : ℕ) (hx : 2560 ≤ Real.log (Real.log x)) :
    3 ≤ sgBrunSieveLevel x := by
  have h1 := half_exp_le_sieveLevel x hx
  have hW := sgBrunExponent_ge_two x hx
  have hexp : Real.exp 2 ≤ Real.exp (sgBrunExponent x) := Real.exp_le_exp.mpr hW
  have h7 := seven_le_exp_two
  have : (3 : ℝ) ≤ (sgBrunSieveLevel x : ℝ) := by linarith
  exact_mod_cast this

/-- `log z ≤ W` — the upper half of the log-sandwich. -/
theorem log_sieveLevel_le (x : ℕ) (hx : 2560 ≤ Real.log (Real.log x)) :
    Real.log (sgBrunSieveLevel x) ≤ sgBrunExponent x := by
  have hpos : (0 : ℝ) < (sgBrunSieveLevel x : ℝ) := by
    have h := three_le_sieveLevel x hx
    positivity
  calc Real.log (sgBrunSieveLevel x) ≤ Real.log (Real.exp (sgBrunExponent x)) :=
        Real.log_le_log hpos (sieveLevel_le_exp x)
    _ = sgBrunExponent x := Real.log_exp _

/-- `1 ≤ log z` eventually — making `log log z` nonnegative. -/
theorem one_le_log_sieveLevel (x : ℕ) (hx : 2560 ≤ Real.log (Real.log x)) :
    1 ≤ Real.log (sgBrunSieveLevel x) := by
  have h := three_le_sieveLevel x hx
  have h1 : Real.log 3 ≤ Real.log (sgBrunSieveLevel x) := by
    apply Real.log_le_log (by norm_num)
    exact_mod_cast h
  have h2 : (1 : ℝ) < Real.log 3 := by linarith [Real.log_three_gt_d9]
  linarith

/-- `log log z ≤ log W` — the key upper bound for the rate conversion. -/
theorem loglog_sieveLevel_le_log_exp (x : ℕ) (hx : 2560 ≤ Real.log (Real.log x)) :
    Real.log (Real.log (sgBrunSieveLevel x)) ≤ Real.log (sgBrunExponent x) := by
  have h1 := one_le_log_sieveLevel x hx
  have h2 := log_sieveLevel_le x hx
  exact Real.log_le_log (by linarith) h2

/-- `log log z ≤ log log x` — the coarser comparison feeding the exact
cancellation in the remainder constraint. -/
theorem loglog_sieveLevel_le_loglog (x : ℕ) (hx : 2560 ≤ Real.log (Real.log x)) :
    Real.log (Real.log (sgBrunSieveLevel x)) ≤ Real.log (Real.log x) := by
  refine (loglog_sieveLevel_le_log_exp x hx).trans ?_
  have ⟨hpos, hnn⟩ := brun_log_pos_of_large x hx
  have hWle : sgBrunExponent x ≤ Real.log x := by
    unfold sgBrunExponent
    apply div_le_self hpos.le
    linarith
  exact Real.log_le_log (by
    have := sgBrunExponent_ge_two x hx
    linarith) hWle

/-- **The tail constraint**: at any `z ≥ 3`, the truncation level dominates the
Rankin exponent. This is a pure `z`-fact — the additive constant `150` in the
truncation level is exactly what makes it need nothing beyond `log log z ≥ 0`. -/
theorem tail_constraint_of_three_le (z : ℕ) (hz : 3 ≤ z) :
    64 * Real.log (Real.log z) + 176 + Real.log 2 + Real.log 3 ≤
      (sgBrunTruncLevel z + 1 : ℝ) * Real.log 3 := by
  have hge := sgBrunTruncLevel_add_one_ge z
  have hllz0 : (0 : ℝ) ≤ Real.log (Real.log z) := by
    apply Real.log_nonneg
    have h1 : Real.log 3 ≤ Real.log z := Real.log_le_log (by norm_num) (by exact_mod_cast hz)
    have h2 : (1 : ℝ) < Real.log 3 := by linarith [Real.log_three_gt_d9]
    linarith
  have hlog3 : (1 : ℝ) < Real.log 3 := by linarith [Real.log_three_gt_d9]
  have hnn : (0 : ℝ) ≤ 80 * Real.log (Real.log z) + 222 := by linarith
  have s1 : (80 * Real.log (Real.log z) + 222) * 1 ≤
      (80 * Real.log (Real.log z) + 222) * Real.log 3 :=
    mul_le_mul_of_nonneg_left hlog3.le hnn
  have s2 : (80 * Real.log (Real.log z) + 222) * Real.log 3 ≤
      (sgBrunTruncLevel z + 1 : ℝ) * Real.log 3 :=
    mul_le_mul_of_nonneg_right hge (zero_le_one.trans hlog3.le)
  have h2l := log_two_lt_one
  have h3l := log_three_lt_two
  linarith

/-- The `602·W` absorption: at `llx ≥ 2560`, the truncation level's additive
constant costs at most a sixth of `log x`. -/
theorem brun_exp602_le_sixth (x : ℕ) (hx : 2560 ≤ Real.log (Real.log x)) :
    602 * sgBrunExponent x ≤ Real.log x / 6 := by
  have ⟨hpos, hnn⟩ := brun_log_pos_of_large x hx
  have hWdef : sgBrunExponent x = Real.log x / (320 * Real.log (Real.log x)) := rfl
  rw [hWdef]
  have h1 : 602 * (Real.log x / (320 * Real.log (Real.log x))) =
      Real.log x * (602 / (320 * Real.log (Real.log x))) := by ring
  rw [h1]
  have h2 : 602 / (320 * Real.log (Real.log x)) ≤ 1 / 6 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 320 * Real.log (Real.log x))]
    linarith
  calc Real.log x * (602 / (320 * Real.log (Real.log x)))
      ≤ Real.log x * (1 / 6) := mul_le_mul_of_nonneg_left h2 hpos.le
    _ = Real.log x / 6 := by ring

/-- The `16·llx` absorption: the tail of the Euler-product exponent costs at
most a sixth of `log x`. -/
theorem brun_16llx_le_sixth (x : ℕ) (hx : 2560 ≤ Real.log (Real.log x)) :
    16 * Real.log (Real.log x) ≤ Real.log x / 6 := by
  have hsq := brun_log_ge_quarter_sq x hx
  have hnn : (0:ℝ) < Real.log (Real.log x) := (brun_log_pos_of_large x hx).2
  nlinarith

/-- The constant absorption: `log 4 + 56 + log 3` costs at most a sixth. -/
theorem brun_consts_le_sixth (x : ℕ) (hx : 2560 ≤ Real.log (Real.log x)) :
    Real.log 4 + 56 + Real.log 3 ≤ Real.log x / 6 := by
  have hsq := brun_log_ge_quarter_sq x hx
  have hnn : (0:ℝ) < Real.log (Real.log x) := (brun_log_pos_of_large x hx).2
  have hlog4 : Real.log 4 < 2 := by
    have h1 : Real.log 4 = Real.log 2 + Real.log 2 := by
      rw [show (4:ℝ) = 2 * 2 from by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    rw [h1]
    have h2 := log_two_lt_one
    linarith
  have h3l := log_three_lt_two
  nlinarith

/-- **The remainder constraint**: at `log log x ≥ 2560`, the remainder is
crushed below `log x`. The dominant term `t·log(2z)` costs exactly half of
`log x` by the exact cancellation `log log x · W = log x/320`; everything else
is lower-order and absorbed in the remaining half. -/
theorem remainder_constraint_at_large (x : ℕ) (hx : 2560 ≤ Real.log (Real.log x)) :
    Real.log 4 + (sgBrunTruncLevel (sgBrunSieveLevel x) : ℝ) *
        Real.log (2 * (sgBrunSieveLevel x : ℝ)) +
        16 * Real.log (Real.log (sgBrunSieveLevel x)) + 56 + Real.log 3 ≤
      Real.log x := by
  have hz3 := three_le_sieveLevel x hx
  have ⟨hpos, hnn⟩ := brun_log_pos_of_large x hx
  have hW2 := sgBrunExponent_ge_two x hx
  have hlogz_le : Real.log (sgBrunSieveLevel x) ≤ sgBrunExponent x := log_sieveLevel_le x hx
  have hllz_llx : Real.log (Real.log (sgBrunSieveLevel x)) ≤ Real.log (Real.log x) :=
    loglog_sieveLevel_le_loglog x hx
  have hllz0 : (0 : ℝ) ≤ Real.log (Real.log (sgBrunSieveLevel x)) := by
    apply Real.log_nonneg
    exact one_le_log_sieveLevel x hx
  have hzr3 : (3 : ℝ) ≤ (sgBrunSieveLevel x : ℝ) := by exact_mod_cast hz3
  have ht_upper : (sgBrunTruncLevel (sgBrunSieveLevel x) : ℝ) ≤
      80 * Real.log (Real.log (sgBrunSieveLevel x)) + 301 := by
    have h := sgBrunTruncLevel_add_one_le (sgBrunSieveLevel x) hz3
    linarith
  have hlog2z : Real.log (2 * (sgBrunSieveLevel x : ℝ)) ≤ 2 * sgBrunExponent x := by
    have hsplit : Real.log (2 * (sgBrunSieveLevel x : ℝ)) =
        Real.log 2 + Real.log (sgBrunSieveLevel x) :=
      Real.log_mul (by norm_num) (by linarith)
    have h2lez : Real.log 2 ≤ Real.log (sgBrunSieveLevel x) := by
      have h1 : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
      have h2 : Real.log 3 ≤ Real.log (sgBrunSieveLevel x) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hz3)
      linarith
    linarith
  have hcancel : Real.log (Real.log x) * sgBrunExponent x = Real.log x / 320 := by
    have hWdef : sgBrunExponent x = Real.log x / (320 * Real.log (Real.log x)) := rfl
    rw [hWdef]
    field_simp
  have hW0 : (0 : ℝ) ≤ sgBrunExponent x := by linarith
  have hdominant : (sgBrunTruncLevel (sgBrunSieveLevel x) : ℝ) *
        Real.log (2 * (sgBrunSieveLevel x : ℝ)) ≤ Real.log x / 2 + 602 * sgBrunExponent x := by
    have h1 : (sgBrunTruncLevel (sgBrunSieveLevel x) : ℝ) *
        Real.log (2 * (sgBrunSieveLevel x : ℝ)) ≤
        (80 * Real.log (Real.log x) + 301) * (2 * sgBrunExponent x) := by
      apply mul_le_mul
      · exact ht_upper.trans (by linarith)
      · exact hlog2z
      · have hzpos2 : (0 : ℝ) < Real.log (2 * (sgBrunSieveLevel x : ℝ)) := by
          apply Real.log_pos
          linarith
        linarith
      · linarith
    have h2 : (80 * Real.log (Real.log x) + 301) * (2 * sgBrunExponent x) =
        160 * (Real.log (Real.log x) * sgBrunExponent x) + 602 * sgBrunExponent x := by ring
    rw [hcancel] at h2
    linarith
  have hA := brun_exp602_le_sixth x hx
  have hB := brun_16llx_le_sixth x hx
  have hC := brun_consts_le_sixth x hx
  linarith

/-- **The assembled exact machine at the eventual parameters**: at
`log log x ≥ 2560`, the survivor count is at least a quarter of `x·V(z)`. -/
theorem count_ge_quarter_eulerProduct_at_large (x : ℕ)
    (hx : 2560 ≤ Real.log (Real.log x)) :
    (sgSurvivorCount x (sgBrunSieveLevel x) : ℝ) ≥
      (x : ℝ) * sgEulerProduct (sgBrunSieveLevel x) / 4 := by
  have hz3 := three_le_sieveLevel x hx
  exact sgSurvivorCount_ge_quarter_eulerProduct x (sgBrunSieveLevel x)
    (sgBrunTruncLevel (sgBrunSieveLevel x)) hz3
    (sgBrunTruncLevel_odd (sgBrunSieveLevel x))
    (tail_constraint_of_three_le (sgBrunSieveLevel x) hz3)
    (remainder_constraint_at_large x hx)

/-- The power-of-exponential conversion: `exp(16·log W) = W^16`. -/
theorem exp_sixteen_log (W : ℝ) (hW : 0 < W) :
    Real.exp (16 * Real.log W) = W ^ 16 := by
  have key := Real.exp_nat_mul (Real.log W) 16
  rw [Real.exp_log hW] at key
  push_cast at key
  exact key

/-- **The rate conversion**: the quartered Euler product dominates the explicit
rate `c·(log log x)^16/(log x)^16` with `c = 320^16·exp(-(56+log 3))/4`. The
exponent `16` — not the literature's `2` — is forced by the constant `8` in the
project's explicit prime-reciprocal input, exactly as documented. -/
theorem eulerProduct_quarter_ge_rate (x : ℕ) (hx : 2560 ≤ Real.log (Real.log x)) :
    (320 ^ 16 * Real.exp (-(56 + Real.log 3)) / 4) *
        (Real.log (Real.log x)) ^ 16 / (Real.log x) ^ 16 ≤
      sgEulerProduct (sgBrunSieveLevel x) / 4 := by
  have hz3 := three_le_sieveLevel x hx
  have hV := sgEulerProduct_ge_exp_neg hz3
  have h1 : Real.log (Real.log (sgBrunSieveLevel x)) ≤ Real.log (sgBrunExponent x) :=
    loglog_sieveLevel_le_log_exp x hx
  have hWpos : (0 : ℝ) < sgBrunExponent x := by
    have := sgBrunExponent_ge_two x hx
    linarith
  have step1 : Real.exp (-(16 * Real.log (sgBrunExponent x) + 56 + Real.log 3)) ≤
      sgEulerProduct (sgBrunSieveLevel x) := by
    refine le_trans ?_ hV
    apply Real.exp_le_exp.mpr
    linarith
  have step2 : Real.exp (-(16 * Real.log (sgBrunExponent x) + 56 + Real.log 3)) =
      (sgBrunExponent x ^ 16)⁻¹ * Real.exp (-(56 + Real.log 3)) := by
    have h16 := exp_sixteen_log (sgBrunExponent x) hWpos
    have e1 : -(16 * Real.log (sgBrunExponent x) + 56 + Real.log 3) =
        -(16 * Real.log (sgBrunExponent x)) + -(56 + Real.log 3) := by ring
    rw [e1, Real.exp_add, Real.exp_neg, h16]
  have hWinv : (sgBrunExponent x)⁻¹ = 320 * Real.log (Real.log x) / Real.log x := by
    have hWdef : sgBrunExponent x = Real.log x / (320 * Real.log (Real.log x)) := rfl
    rw [hWdef, inv_div]
  have step3 : (sgBrunExponent x ^ 16)⁻¹ =
      (320 * Real.log (Real.log x)) ^ 16 / (Real.log x) ^ 16 := by
    calc (sgBrunExponent x ^ 16)⁻¹
        = ((sgBrunExponent x)⁻¹) ^ 16 := by rw [← inv_pow]
      _ = (320 * Real.log (Real.log x) / Real.log x) ^ 16 := by rw [hWinv]
      _ = (320 * Real.log (Real.log x)) ^ 16 / (Real.log x) ^ 16 := by rw [div_pow]
  have step4 : (320 * Real.log (Real.log x)) ^ 16 =
      320 ^ 16 * (Real.log (Real.log x)) ^ 16 := by rw [mul_pow]
  have hall : Real.exp (-(16 * Real.log (sgBrunExponent x) + 56 + Real.log 3)) / 4 =
      (320 ^ 16 * Real.exp (-(56 + Real.log 3)) / 4) *
        (Real.log (Real.log x)) ^ 16 / (Real.log x) ^ 16 := by
    rw [step2, step3, step4]
    ring
  have hfin := div_le_div_of_nonneg_right step1 (by norm_num : (0:ℝ) ≤ 4)
  rw [hall] at hfin
  exact hfin

/-- The constant is positive. -/
theorem brun_const_pos :
    (0 : ℝ) < 320 ^ 16 * Real.exp (-(56 + Real.log 3)) / 4 := by positivity

/-- **The endpoint theorem** — the project's first positive lower bound
(`docs/sg_brun_sieve.md` §2.4 item 4). There exist `c > 0` and `x₀` such that
for all `x ≥ x₀`, the Sophie Germain survivor count at the explicit sieve
level `z(x) = ⌊exp(log x/(320·log log x))⌋` satisfies

  `sgSurvivorCount x (z x) ≥ c·x·(log log x)^16/(log x)^16`.

The exponent `16` is what the machine delivers from the project's explicit
prime-reciprocal input `primeReciprocalSum_le_eight_log_log_add_twenty`; the
literature's exponent `2` requires Mertens' second theorem at the correct
constant, absent from the pinned mathlib. Unconditional — no black-boxed
inputs anywhere in the chain. -/
theorem sg_brun_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℕ, ∀ x ≥ x₀,
      (sgSurvivorCount x (sgBrunSieveLevel x) : ℝ) ≥
        c * (x : ℝ) * (Real.log (Real.log x)) ^ 16 / (Real.log x) ^ 16 := by
  have htend : Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hev : ∀ᶠ x : ℕ in atTop, 2560 ≤ Real.log (Real.log x) :=
    htend.eventually_ge_atTop 2560
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp hev
  refine ⟨320 ^ 16 * Real.exp (-(56 + Real.log 3)) / 4, brun_const_pos, x₀, fun x hxl => ?_⟩
  have hx : 2560 ≤ Real.log (Real.log x) := hx₀ x hxl
  have hcount := count_ge_quarter_eulerProduct_at_large x hx
  have hrate := eulerProduct_quarter_ge_rate x hx
  have hxnn : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hmul : (x : ℝ) * ((320 ^ 16 * Real.exp (-(56 + Real.log 3)) / 4) *
      (Real.log (Real.log x)) ^ 16 / (Real.log x) ^ 16) ≤
      (x : ℝ) * (sgEulerProduct (sgBrunSieveLevel x) / 4) :=
    mul_le_mul_of_nonneg_left hrate hxnn
  have hrw : (x : ℝ) * ((320 ^ 16 * Real.exp (-(56 + Real.log 3)) / 4) *
      (Real.log (Real.log x)) ^ 16 / (Real.log x) ^ 16) =
      (320 ^ 16 * Real.exp (-(56 + Real.log 3)) / 4) * (x : ℝ) *
        (Real.log (Real.log x)) ^ 16 / (Real.log x) ^ 16 := by ring
  rw [hrw] at hmul
  have hcount' : (x : ℝ) * (sgEulerProduct (sgBrunSieveLevel x) / 4) ≤
      (sgSurvivorCount x (sgBrunSieveLevel x) : ℝ) := by
    have h := hcount
    rw [mul_div_assoc] at h
    exact h
  exact hmul.trans hcount' 

end PsiQ2
