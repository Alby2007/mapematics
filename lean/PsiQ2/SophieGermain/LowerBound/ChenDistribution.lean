import PsiQ2.SophieGermain.LowerBound.MoebiusPNT
import PsiQ2.SophieGermain.LowerBound.ChenMap

/-!
# The Chen boundary, part 1: the distribution layer from Siegel–Walfisz (Brief 71)

This file proves the Bombieri–Vinogradov theorem for the Chen sequence — primes
`p ∈ (x, 2x]` with `r ∣ 2p + 1` — in the form the registered Chen obligations use,
from `siegelWalfisz_obligation`, and derives three of those obligations from it:
`wellFactorableBV_obligation`, `typeI_obligation` and `typeII_obligation`.

**The route.** For odd `r ⩽ x`, `r ∣ 2p + 1` exactly when `p ≡ (r − 1)/2 (mod r)`, and
every prime `p > x` is coprime to `r`. So `msRemainder x r` splits into
- the coprime-mean discrepancy of primes in `(x, 2x]` in one reduced class, which Abel
  summation against `1/log n` bounds by the `θ`-discrepancy, and that by the
  `Λ`-discrepancy of Theorem 28 (`bombieriVinogradov_of_siegelWalfisz`) plus
  `2(ψ − θ) ⩽ 4√y log y`; and
- `(1/φ(r))·(π(x, 2x] − Σ_{x⩽n<2x} 1/log(n + 1))`, which the Prime Number Theorem with
  log-power error bounds, again by Abel summation.
No logarithmic integral is needed.

**Conditional.** Everything here assumes `siegelWalfisz_obligation`, which is not proved
in this project and is ineffective (Siegel's theorem). The three obligations become
reduced, not proved, and stay registered and frozen. The Chen chain stays conditional on
`chenL3MissingSpan` (the linear sieve and the constants),
`almostPrimeDistribution_obligation` and `nonConcentration_obligation`; no positive
Chen-weighted count is proved here. Chen's theorem is a known theorem, and the derivation
is a standard use of Bombieri–Vinogradov (the reviewer's observation), not new
mathematics. Nothing here is evidence about Sophie Germain primes themselves.
-/

namespace PsiQ2

open Finset

noncomputable section

namespace ChenDistribution

open TypeI Vaughan

section Abel

/-! ## Abel summation on `(x, x + k]` -/

/-- **Abel summation**, as an identity on `(x, x + k]`. -/
theorem abel_identity (E : ℕ → ℂ) (w : ℕ → ℝ) (x : ℕ) : ∀ k : ℕ,
    ∑ i ∈ Ioc x (x + k), (E i - E (i - 1)) * (w i : ℂ) + E x * (w (x + 1) : ℂ)
        - E (x + k) * (w (x + k + 1) : ℂ) =
      ∑ i ∈ Ioc x (x + k), E i * ((w i - w (i + 1) : ℝ) : ℂ)
  | 0 => by simp
  | k + 1 => by
    have ih := abel_identity E w x k
    rw [show x + (k + 1) = x + k + 1 by ring, sum_Ioc_succ_top (by omega),
      sum_Ioc_succ_top (by omega), show x + k + 1 - 1 = x + k by omega]
    push_cast at ih ⊢
    linear_combination ih

/-- Telescoping on `(x, x + k]`. -/
theorem sum_Ioc_telescope (w : ℕ → ℝ) (x : ℕ) : ∀ k : ℕ,
    ∑ i ∈ Ioc x (x + k), (w i - w (i + 1)) = w (x + 1) - w (x + k + 1)
  | 0 => by simp
  | k + 1 => by
    rw [show x + (k + 1) = x + k + 1 by ring, sum_Ioc_succ_top (by omega),
      sum_Ioc_telescope w x k]
    ring

/-- **The Abel bound**: if `‖E‖ ⩽ M` on `[x, x + k]` and `w ⩾ 0` decreases on
`(x, x + k + 1]`, then `‖Σ_{x<i⩽x+k} (E(i) − E(i − 1)) w(i)‖ ⩽ 2M w(x + 1)`. -/
theorem abel_bound (E : ℕ → ℂ) (w : ℕ → ℝ) (x k : ℕ) (M : ℝ)
    (hE : ∀ i, x ≤ i → i ≤ x + k → ‖E i‖ ≤ M) (hw0 : ∀ i, 0 ≤ w i)
    (hwm : ∀ i, x < i → i ≤ x + k → w (i + 1) ≤ w i) :
    ‖∑ i ∈ Ioc x (x + k), (E i - E (i - 1)) * (w i : ℂ)‖ ≤ 2 * M * w (x + 1) := by
  have hid := abel_identity E w x k
  have hS : ∑ i ∈ Ioc x (x + k), (E i - E (i - 1)) * (w i : ℂ) =
      ∑ i ∈ Ioc x (x + k), E i * ((w i - w (i + 1) : ℝ) : ℂ) - E x * (w (x + 1) : ℂ)
        + E (x + k) * (w (x + k + 1) : ℂ) := by
    linear_combination hid
  rw [hS]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hE x le_rfl (by omega))
  have h1 : ‖∑ i ∈ Ioc x (x + k), E i * ((w i - w (i + 1) : ℝ) : ℂ)‖ ≤
      M * (w (x + 1) - w (x + k + 1)) := by
    refine (norm_sum_le _ _).trans ?_
    rw [← sum_Ioc_telescope w x k, mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mem_Ioc] at hi
    have hd : 0 ≤ w i - w (i + 1) := by linarith [hwm i hi.1 hi.2]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd]
    exact mul_le_mul_of_nonneg_right (hE i hi.1.le hi.2) hd
  have h2 : ‖E x * (w (x + 1) : ℂ)‖ ≤ M * w (x + 1) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 _)]
    exact mul_le_mul_of_nonneg_right (hE x le_rfl (by omega)) (hw0 _)
  have h3 : ‖E (x + k) * (w (x + k + 1) : ℂ)‖ ≤ M * w (x + k + 1) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 _)]
    exact mul_le_mul_of_nonneg_right (hE (x + k) (by omega) le_rfl) (hw0 _)
  calc ‖∑ i ∈ Ioc x (x + k), E i * ((w i - w (i + 1) : ℝ) : ℂ) - E x * (w (x + 1) : ℂ)
        + E (x + k) * (w (x + k + 1) : ℂ)‖
      ≤ ‖∑ i ∈ Ioc x (x + k), E i * ((w i - w (i + 1) : ℝ) : ℂ)‖ +
          ‖E x * (w (x + 1) : ℂ)‖ + ‖E (x + k) * (w (x + k + 1) : ℂ)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ M * (w (x + 1) - w (x + k + 1)) + M * w (x + 1) + M * w (x + k + 1) := by
        linarith
    _ = 2 * M * w (x + 1) := by ring

/-- The weight `1/log n`. -/
def invLog (n : ℕ) : ℝ := 1 / Real.log n

theorem invLog_nonneg (n : ℕ) : 0 ≤ invLog n := by
  unfold invLog
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact div_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hn))

theorem invLog_succ_le {n : ℕ} (hn : 2 ≤ n) : invLog (n + 1) ≤ invLog n := by
  unfold invLog
  have h1 : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  exact one_div_le_one_div_of_le h1
    (Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by push_cast; linarith))

end Abel

section Increments

/-! ## The `θ`-sequence and increments of the discrepancy -/

/-- `θ`-weights: `log p` at primes, `0` elsewhere. -/
def thetaSeq (n : ℕ) : ℂ := if n.Prime then (Real.log n : ℂ) else 0

/-- **One step of the discrepancy.** -/
theorem apDiscrepancy_succ (f : ℕ → ℂ) (n q a : ℕ) :
    apDiscrepancy f (n + 1) q a - apDiscrepancy f n q a =
      (if Nat.ModEq q (n + 1) a then f (n + 1) else 0) -
        (Nat.totient q : ℂ)⁻¹ * (if Nat.Coprime (n + 1) q then f (n + 1) else 0) := by
  unfold apDiscrepancy
  simp only [sum_filter]
  rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega)]
  ring

/-- **The prime discrepancy on `(x, 2x]`**: primes in the class `a` minus `1/φ(q)` times
the primes coprime to `q`. -/
def primeDisc (x q a : ℕ) : ℂ :=
  ∑ n ∈ Ioc x (2 * x), (if n.Prime ∧ Nat.ModEq q n a then (1 : ℂ) else 0) -
    (Nat.totient q : ℂ)⁻¹ * ∑ n ∈ Ioc x (2 * x), (if n.Prime ∧ Nat.Coprime n q then (1 : ℂ) else 0)

/-- **The prime discrepancy as an Abel sum** of the `θ`-discrepancy against `1/log n`. -/
theorem primeDisc_eq_abel (x q a : ℕ) :
    primeDisc x q a = ∑ n ∈ Ioc x (x + x),
      (apDiscrepancy thetaSeq n q a - apDiscrepancy thetaSeq (n - 1) q a) * (invLog n : ℂ) := by
  rw [primeDisc, mul_sum, ← sum_sub_distrib, two_mul]
  refine sum_congr rfl fun n hn => ?_
  rw [mem_Ioc] at hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show m + 1 - 1 = m by omega, apDiscrepancy_succ]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hlog : Real.log (((m + 1 : ℕ) : ℝ)) ≠ 0 :=
    (Real.log_pos (by push_cast; linarith)).ne'
  have hlogC : ((Real.log (((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog
  have hinv : ((invLog (m + 1) : ℝ) : ℂ) = ((Real.log (((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ)⁻¹ := by
    unfold invLog
    push_cast
    ring
  rw [hinv]
  unfold thetaSeq
  generalize ((Real.log (((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) = L at hlogC ⊢
  have hL := mul_inv_cancel₀ hlogC
  split_ifs <;> first
    | (exfalso; tauto)
    | ring1
    | linear_combination (-1 : ℂ) * hL
    | linear_combination ((Nat.totient q : ℂ)⁻¹) * hL
    | linear_combination ((Nat.totient q : ℂ)⁻¹ - 1) * hL

end Increments

section Comparison

/-! ## The `θ`-discrepancy against the `Λ`-discrepancy -/

/-- Prime-power weights: `Λ(n)` at proper prime powers, `0` elsewhere. -/
def ppSeq (n : ℕ) : ℂ := if n.Prime then 0 else (ArithmeticFunction.vonMangoldt n : ℂ)

theorem mangoldtSeq_eq_add (n : ℕ) : mangoldtSeq n = thetaSeq n + ppSeq n := by
  unfold mangoldtSeq thetaSeq ppSeq
  split_ifs with hp
  · rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
    simp
  · simp

/-- **The trivial discrepancy bound**: `‖Δ_f(y; q, a)‖ ⩽ 2 Σ_{n⩽y} ‖f(n)‖`. -/
theorem norm_apDiscrepancy_le_two_sum (f : ℕ → ℂ) (y q a : ℕ) (hq : 1 ≤ q) :
    ‖apDiscrepancy f y q a‖ ≤ 2 * ∑ n ∈ Icc 1 y, ‖f n‖ := by
  unfold apDiscrepancy
  have hφ : (1 : ℝ) ≤ Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr hq
  have hsub : ∀ (P : ℕ → Prop) [DecidablePred P],
      ‖∑ n ∈ (Icc 1 y).filter P, f n‖ ≤ ∑ n ∈ Icc 1 y, ‖f n‖ := fun P _ =>
    (norm_sum_le _ _).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => norm_nonneg _)
  have h3 : ‖((Nat.totient q : ℂ))⁻¹‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ hφ
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  have hS := sum_nonneg (fun n (_ : n ∈ Icc 1 y) => norm_nonneg (f n))
  have h1 := hsub (fun n => Nat.ModEq q n a)
  have h2 := hsub (fun n => Nat.Coprime n q)
  have h4 := mul_le_mul h3 h2 (norm_nonneg _) zero_le_one
  linarith

/-- `Σ_{n⩽y} ‖pp(n)‖ = ψ(y) − θ(y)`. -/
theorem sum_norm_ppSeq (y : ℕ) :
    ∑ n ∈ Icc 1 y, ‖ppSeq n‖ = Chebyshev.psi y - Chebyshev.theta y := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter,
    show Ioc 0 y = Icc 1 y by ext n; simp only [mem_Ioc, mem_Icc]; omega]
  refine sum_congr rfl fun n _ => ?_
  unfold ppSeq
  split_ifs with hp
  · simp
  · rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

/-- **The `θ`-discrepancy is the `Λ`-discrepancy up to `4√y log y`.** -/
theorem norm_apDiscrepancy_theta_le (y q a : ℕ) (hq : 1 ≤ q) (hy : 1 ≤ y) :
    ‖apDiscrepancy thetaSeq y q a‖ ≤
      ‖apDiscrepancy mangoldtSeq y q a‖ + 4 * (Real.sqrt y * Real.log y) := by
  have hsplit : apDiscrepancy thetaSeq y q a =
      apDiscrepancy mangoldtSeq y q a - apDiscrepancy ppSeq y q a := by
    rw [← apDiscrepancy_sub]
    exact apDiscrepancy_congr (fun n _ => by rw [mangoldtSeq_eq_add]; ring) y q a
  have hpp := norm_apDiscrepancy_le_two_sum ppSeq y q a hq
  rw [sum_norm_ppSeq] at hpp
  have hps := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (x := (y : ℝ)) (by exact_mod_cast hy)
  have habs := le_abs_self (Chebyshev.psi y - Chebyshev.theta y)
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  linarith

end Comparison

section Remainder

/-! ## The Chen remainder as a prime discrepancy plus a prime-count error -/

/-- One step of `θ`. -/
theorem theta_succ (m : ℕ) :
    Chebyshev.theta ((m + 1 : ℕ) : ℝ) - Chebyshev.theta (m : ℝ) =
      if (m + 1).Prime then Real.log ((m + 1 : ℕ) : ℝ) else 0 := by
  rw [Chebyshev.theta, Chebyshev.theta, Nat.floor_natCast, Nat.floor_natCast, sum_filter,
    sum_filter, sum_Ioc_succ_top (by omega)]
  ring

theorem gcd_odd_two (k : ℕ) : Nat.gcd (2 * k + 1) 2 = 1 := by
  rw [Nat.gcd_comm, Nat.gcd_rec, show (2 * k + 1) % 2 = 1 by omega]
  rfl

/-- **The class of the Chen sequence**: for odd `r`, `r ∣ 2p + 1 ⟺ p ≡ r/2 (mod r)`. -/
theorem dvd_two_mul_add_one_iff {r : ℕ} (hr : Odd r) (p : ℕ) :
    r ∣ 2 * p + 1 ↔ Nat.ModEq r p (r / 2) := by
  obtain ⟨k, rfl⟩ := hr
  rw [show (2 * k + 1) / 2 = k by omega]
  have hz : Nat.ModEq (2 * k + 1) (2 * k + 1) 0 := Nat.modEq_zero_iff_dvd.2 dvd_rfl
  constructor
  · intro h
    have h1 : Nat.ModEq (2 * k + 1) (2 * p + 1) (2 * k + 1) :=
      (Nat.modEq_zero_iff_dvd.2 h).trans hz.symm
    exact Nat.ModEq.cancel_left_of_coprime (gcd_odd_two k) (Nat.ModEq.add_right_cancel' 1 h1)
  · intro h
    exact Nat.modEq_zero_iff_dvd.1 (((h.mul_left 2).add_right 1).trans hz)

theorem coprime_half_odd {r : ℕ} (hr : Odd r) : Nat.Coprime (r / 2) r := by
  obtain ⟨k, rfl⟩ := hr
  rw [show (2 * k + 1) / 2 = k by omega]
  rw [show 2 * k + 1 = k * 2 + 1 by ring]
  exact (Nat.coprime_mul_left_add_right k 1 2).2 (Nat.coprime_one_right k)

theorem coprime_of_prime_gt {n r x : ℕ} (hn : n.Prime) (hxn : x < n) (hr : 1 ≤ r)
    (hrx : r ≤ x) : Nat.Coprime n r :=
  (Nat.Prime.coprime_iff_not_dvd hn).2 fun h => by
    have := Nat.le_of_dvd (by omega) h
    omega

/-- The number of primes in `(x, 2x]`. -/
def primeCountDyadic (x : ℕ) : ℝ := ∑ n ∈ Ioc x (2 * x), if n.Prime then (1 : ℝ) else 0

/-- **The decomposition of the Chen remainder** for odd `r ⩽ x`. -/
theorem msRemainder_eq (x r : ℕ) (hr : Odd r) (hr1 : 1 ≤ r) (hrx : r ≤ x) :
    (msRemainder x r : ℂ) = primeDisc x r (r / 2) +
      (Nat.totient r : ℂ)⁻¹ * ((primeCountDyadic x - msLogWeightSum x : ℝ) : ℂ) := by
  have hcount : (msPrimeAPCount x r : ℂ) =
      ∑ n ∈ Ioc x (2 * x), (if n.Prime ∧ Nat.ModEq r n (r / 2) then (1 : ℂ) else 0) := by
    rw [msPrimeAPCount, Finset.natCast_card_filter, Ico_add_one_add_one_eq_Ioc]
    refine sum_congr rfl fun n _ => ?_
    simp only [dvd_two_mul_add_one_iff hr n]
  have hcop : ∑ n ∈ Ioc x (2 * x), (if n.Prime ∧ Nat.Coprime n r then (1 : ℂ) else 0) =
      ((primeCountDyadic x : ℝ) : ℂ) := by
    rw [primeCountDyadic]
    push_cast
    refine sum_congr rfl fun n hn => ?_
    rw [mem_Ioc] at hn
    by_cases hp : n.Prime
    · simp [hp, coprime_of_prime_gt hp hn.1 hr1 hrx]
    · simp [hp]
  rw [msRemainder, primeDisc, hcop]
  push_cast
  rw [hcount]
  ring

/-- `Σ_{x⩽n<2x} 1/log(n + 1) = Σ_{x<n⩽2x} 1/log n`. -/
theorem msLogWeightSum_eq (x : ℕ) : msLogWeightSum x = ∑ n ∈ Ioc x (2 * x), invLog n := by
  rw [msLogWeightSum, ← Ico_add_one_add_one_eq_Ioc, ← Finset.sum_Ico_add' invLog x (2 * x) 1]
  refine sum_congr rfl fun n _ => ?_
  unfold invLog
  push_cast
  rfl

/-- **The prime-count error as an Abel sum** of `θ(n) − n` against `1/log n`. -/
theorem primeCount_sub_eq_abel (x : ℕ) :
    primeCountDyadic x - msLogWeightSum x = ∑ n ∈ Ioc x (x + x),
      ((Chebyshev.theta (n : ℝ) - n) - (Chebyshev.theta ((n - 1 : ℕ) : ℝ) - (n - 1 : ℕ))) *
        invLog n := by
  rw [primeCountDyadic, msLogWeightSum_eq, ← sum_sub_distrib, two_mul]
  refine sum_congr rfl fun n hn => ?_
  rw [mem_Ioc] at hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show m + 1 - 1 = m by omega]
  have hth := theta_succ m
  have hlog : Real.log (((m + 1 : ℕ) : ℝ)) ≠ 0 :=
    (Real.log_pos (by push_cast; have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
                      linarith)).ne'
  have hsplit : (Chebyshev.theta ((m + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) -
      (Chebyshev.theta (m : ℝ) - (m : ℝ)) =
        (if (m + 1).Prime then Real.log ((m + 1 : ℕ) : ℝ) else 0) - 1 := by
    rw [← hth]
    push_cast
    ring
  rw [hsplit]
  unfold invLog
  split_ifs
  · field_simp
  · ring

end Remainder

section PerModulus

/-! ## One modulus, then the sum over moduli -/

theorem invLog_le_two {n : ℕ} (hn : 2 ≤ n) : invLog n ≤ 2 := by
  unfold invLog
  have h2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have := Real.log_two_gt_d9
  rw [div_le_iff₀ (by linarith)]
  linarith

theorem maxDiscrepancy_nonneg (f : ℕ → ℂ) (x q : ℕ) (hq : 1 ≤ q) :
    0 ≤ maxDiscrepancy f x q :=
  (norm_nonneg _).trans
    (norm_apDiscrepancy_le_maxDiscrepancy f (y := 0) (a := 1) (Nat.zero_le x) hq
      (Nat.coprime_one_left q))

/-- **The prime-count error**: if `|θ(n) − n| ⩽ M` on `[x, 2x]`, then
`|π(x, 2x] − Σ_{x⩽n<2x} 1/log(n + 1)| ⩽ 4M`. -/
theorem abs_primeCount_sub_le (x : ℕ) (hx : 1 ≤ x) (M : ℝ)
    (hM : ∀ n, x ≤ n → n ≤ x + x → |Chebyshev.theta (n : ℝ) - n| ≤ M) :
    |primeCountDyadic x - msLogWeightSum x| ≤ 4 * M := by
  set E : ℕ → ℂ := fun n => ((Chebyshev.theta (n : ℝ) - n : ℝ) : ℂ) with hE
  have hab := abel_bound E invLog x x M
    (fun i h1 h2 => by
      simp only [hE, Complex.norm_real, Real.norm_eq_abs]
      exact hM i h1 h2)
    invLog_nonneg (fun i h1 _ => invLog_succ_le (by omega))
  have heq : ((primeCountDyadic x - msLogWeightSum x : ℝ) : ℂ) =
      ∑ i ∈ Ioc x (x + x), (E i - E (i - 1)) * (invLog i : ℂ) := by
    rw [primeCount_sub_eq_abel]
    simp only [hE]
    push_cast
    rfl
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x le_rfl (by omega))
  rw [← Real.norm_eq_abs, ← Complex.norm_real, heq]
  refine hab.trans ?_
  have := invLog_le_two (n := x + 1) (by omega)
  nlinarith

/-- **The prime discrepancy** is at most `4(max Δ_Λ + 4√(2x) log 2x)`. -/
theorem norm_primeDisc_le (x q a : ℕ) (hx : 1 ≤ x) (hq : 1 ≤ q) (ha : Nat.Coprime a q) :
    ‖primeDisc x q a‖ ≤ 4 * (maxDiscrepancy mangoldtSeq (2 * x) q +
      4 * (Real.sqrt (2 * x) * Real.log (2 * x))) := by
  rw [primeDisc_eq_abel]
  have hx2 : (1 : ℝ) ≤ 2 * x := by
    have : (1 : ℝ) ≤ x := by exact_mod_cast hx
    linarith
  have hM0 : 0 ≤ maxDiscrepancy mangoldtSeq (2 * x) q +
      4 * (Real.sqrt (2 * x) * Real.log (2 * x)) := by
    have := maxDiscrepancy_nonneg mangoldtSeq (2 * x) q hq
    have := Real.log_nonneg hx2
    positivity
  refine (abel_bound _ invLog x x (maxDiscrepancy mangoldtSeq (2 * x) q +
      4 * (Real.sqrt (2 * x) * Real.log (2 * x))) ?_ invLog_nonneg
    (fun i h1 _ => invLog_succ_le (by omega))).trans ?_
  · intro i h1 h2
    have hi1 : 1 ≤ i := by omega
    refine (norm_apDiscrepancy_theta_le i q a hq hi1).trans (add_le_add ?_ ?_)
    · exact norm_apDiscrepancy_le_maxDiscrepancy _ (by omega) hq ha
    · have hi : (i : ℝ) ≤ 2 * x := by exact_mod_cast (by omega : i ≤ 2 * x)
      have hi0 : (1 : ℝ) ≤ i := by exact_mod_cast hi1
      have hs := Real.sqrt_le_sqrt hi
      have hl := Real.log_le_log (by linarith) hi
      have hl0 := Real.log_nonneg hi0
      have hs0 := Real.sqrt_nonneg (i : ℝ)
      have := mul_le_mul hs hl hl0 (Real.sqrt_nonneg _)
      linarith
  · have := invLog_le_two (n := x + 1) (by omega)
    nlinarith

/-- **One modulus**: for odd `r ⩽ x`,
`|R(x, r)| ⩽ 4(max Δ_Λ(2x; r) + 4√(2x) log 2x) + 4M/φ(r)`. -/
theorem abs_msRemainder_le (x r : ℕ) (hr : Odd r) (hr1 : 1 ≤ r) (hrx : r ≤ x) (M : ℝ)
    (hM : ∀ n, x ≤ n → n ≤ x + x → |Chebyshev.theta (n : ℝ) - n| ≤ M) :
    |msRemainder x r| ≤ 4 * (maxDiscrepancy mangoldtSeq (2 * x) r +
      4 * (Real.sqrt (2 * x) * Real.log (2 * x))) + (Nat.totient r : ℝ)⁻¹ * (4 * M) := by
  have hx : 1 ≤ x := by omega
  rw [← Real.norm_eq_abs, ← Complex.norm_real, msRemainder_eq x r hr hr1 hrx]
  refine (norm_add_le _ _).trans
    (add_le_add (norm_primeDisc_le x r (r / 2) hx hr1 (coprime_half_odd hr)) ?_)
  rw [norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (abs_primeCount_sub_le x hx M hM) (by positivity)

/-- **The sum over odd moduli up to `D ⩽ x`.** -/
theorem sum_abs_msRemainder_le (x D : ℕ) (hD : D ≤ x) (M : ℝ)
    (hM : ∀ n, x ≤ n → n ≤ x + x → |Chebyshev.theta (n : ℝ) - n| ≤ M) :
    ∑ r ∈ (Icc 1 D).filter (fun r => Odd r), |msRemainder x r| ≤
      4 * ∑ r ∈ Icc 1 D, maxDiscrepancy mangoldtSeq (2 * x) r +
        16 * D * (Real.sqrt (2 * x) * Real.log (2 * x)) +
          4 * M * (Real.exp 1 * (1 + Real.log D)) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x le_rfl (by omega))
  have hc0 : 0 ≤ Real.sqrt (2 * x) * Real.log (2 * x) := by
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp
    · have : (1 : ℝ) ≤ 2 * x := by
        have : (1 : ℝ) ≤ x := by exact_mod_cast hx
        linarith
      have := Real.log_nonneg this
      positivity
  set c := Real.sqrt (2 * x) * Real.log (2 * x)
  set g : ℕ → ℝ := fun r => 4 * (maxDiscrepancy mangoldtSeq (2 * x) r + 4 * c) +
    (Nat.totient r : ℝ)⁻¹ * (4 * M) with hg
  have h1 : ∑ r ∈ (Icc 1 D).filter (fun r => Odd r), |msRemainder x r| ≤
      ∑ r ∈ (Icc 1 D).filter (fun r => Odd r), g r := by
    refine sum_le_sum fun r hr => ?_
    rw [mem_filter, mem_Icc] at hr
    exact abs_msRemainder_le x r hr.2 hr.1.1 (by omega) M hM
  have h2 : ∑ r ∈ (Icc 1 D).filter (fun r => Odd r), g r ≤ ∑ r ∈ Icc 1 D, g r := by
    refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun r hr _ => ?_
    rw [mem_Icc] at hr
    have := maxDiscrepancy_nonneg mangoldtSeq (2 * x) r hr.1
    simp only [hg]
    positivity
  have h3 : ∑ r ∈ Icc 1 D, g r = 4 * ∑ r ∈ Icc 1 D, maxDiscrepancy mangoldtSeq (2 * x) r +
      16 * D * c + 4 * M * ∑ r ∈ Icc 1 D, (1 : ℝ) / (Nat.totient r : ℝ) := by
    simp only [hg, sum_add_distrib, ← sum_mul, ← mul_sum, sum_const, Nat.card_Icc,
      nsmul_eq_mul, one_div]
    push_cast
    ring
  have h4 := sum_inv_totient_le_exp_mul_one_add_log D
  rw [h3] at h2
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 4 * M)
  linarith

end PerModulus

section Eventual

/-! ## The three terms, each against `x/(3(log x)^A)`, and the thresholds -/

/-- The Bombieri–Vinogradov term. -/
theorem bound_bv_term (K X L L2 A : ℝ) (hK0 : 0 ≤ K) (hX : 0 ≤ X) (hA : 0 ≤ A) (hL : 0 < L)
    (hLL2 : L ≤ L2) (hK : 24 * K ≤ L) :
    4 * (K * (2 * X) / L2 ^ (A + 1)) ≤ X / (3 * L ^ A) := by
  have hLA := Real.rpow_pos_of_pos hL A
  have hpow : L ^ (A + 1) ≤ L2 ^ (A + 1) := Real.rpow_le_rpow hL.le hLL2 (by linarith)
  rw [Real.rpow_add_one hL.ne' A] at hpow
  have hden : 0 < L ^ A * L := by positivity
  have h1 : K * (2 * X) / L2 ^ (A + 1) ≤ K * (2 * X) / (L ^ A * L) :=
    div_le_div_of_nonneg_left (by positivity) hden hpow
  have h2 : 4 * (K * (2 * X) / (L ^ A * L)) ≤ X / (3 * L ^ A) := by
    rw [mul_div_assoc', div_le_div_iff₀ hden (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hX hLA.le) (sub_nonneg.2 hK)]
  linarith

/-- `X^{1/2−ε} · √X · X^ε = X`. -/
theorem rpow_half_sub_mul_sqrt (X ε : ℝ) (hX : 0 < X) :
    X ^ (1 / 2 - ε) * Real.sqrt X * X ^ ε = X := by
  rw [Real.sqrt_eq_rpow, mul_assoc, mul_comm (X ^ (1 / 2 : ℝ)), ← mul_assoc,
    ← Real.rpow_add hX, ← Real.rpow_add hX]
  norm_num

theorem sqrt_two_mul_le (X : ℝ) (hX : 0 ≤ X) : Real.sqrt (2 * X) ≤ 2 * Real.sqrt X := by
  have h4 : Real.sqrt (4 * X) = 2 * Real.sqrt X := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [← h4]
  exact Real.sqrt_le_sqrt (by linarith)

/-- The middle term `16 D √(2x) log 2x`. -/
theorem bound_middle_term (X L ε A D : ℝ) (hX : 1 ≤ X) (hL : 0 < L)
    (hD : D ≤ 2 * X ^ (1 / 2 - ε)) (hL2 : Real.log (2 * X) ≤ 2 * L)
    (h : 384 * L ^ (A + 1) ≤ X ^ ε) :
    16 * D * (Real.sqrt (2 * X) * Real.log (2 * X)) ≤ X / (3 * L ^ A) := by
  have hX0 : 0 < X := by linarith
  have hLA := Real.rpow_pos_of_pos hL A
  have hs := sqrt_two_mul_le X hX0.le
  have hlog0 : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  have hA1 : L ^ (A + 1) = L ^ A * L := Real.rpow_add_one hL.ne' A
  have hP := rpow_half_sub_mul_sqrt X ε hX0
  have hPnn : 0 ≤ X ^ (1 / 2 - ε) * Real.sqrt X := by positivity
  rw [le_div_iff₀ (by positivity)]
  calc 16 * D * (Real.sqrt (2 * X) * Real.log (2 * X)) * (3 * L ^ A)
      ≤ 16 * (2 * X ^ (1 / 2 - ε)) * ((2 * Real.sqrt X) * (2 * L)) * (3 * L ^ A) := by
        gcongr
    _ = 384 * L ^ (A + 1) * (X ^ (1 / 2 - ε) * Real.sqrt X) := by rw [hA1]; ring
    _ ≤ X ^ ε * (X ^ (1 / 2 - ε) * Real.sqrt X) := mul_le_mul_of_nonneg_right h hPnn
    _ = X := by linear_combination hP

/-- The prime-count term `4M·e(1 + log D)` with `M = C·2x/(log x)^{A+2}`. -/
theorem bound_prime_count_term (C X L A D : ℝ) (hC : 0 ≤ C) (hX : 0 ≤ X) (hL : 1 ≤ L)
    (hD : Real.log D ≤ L) (h : 144 * C ≤ L) :
    4 * (C * (2 * X) / L ^ (A + 2)) * (Real.exp 1 * (1 + Real.log D)) ≤ X / (3 * L ^ A) := by
  have hL0 : 0 < L := by linarith
  have hLA := Real.rpow_pos_of_pos hL0 A
  have hA2 : L ^ (A + 2) = L ^ A * L ^ 2 := by
    rw [Real.rpow_add hL0, Real.rpow_two]
  have he := Real.exp_one_lt_d9
  have he0 := Real.exp_pos 1
  have h1 : Real.exp 1 * (1 + Real.log D) ≤ 6 * L := by
    rcases le_or_gt 0 (1 + Real.log D) with hpos | hneg
    · nlinarith
    · nlinarith
  rw [hA2]
  have hden : 0 < L ^ A * L ^ 2 := by positivity
  have hQ : 0 ≤ 24 * C * X * L ^ A := by positivity
  rw [show 4 * (C * (2 * X) / (L ^ A * L ^ 2)) * (Real.exp 1 * (1 + Real.log D)) =
      (8 * C * X * (Real.exp 1 * (1 + Real.log D))) / (L ^ A * L ^ 2) by ring,
    div_le_div_iff₀ hden (by positivity)]
  have k1 := mul_le_mul_of_nonneg_left h1 hQ
  have k2 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ X * L * L ^ A)
  nlinarith

/-- **The level condition of Bombieri–Vinogradov** at `2x`. -/
theorem bv_level_cond (X ε B : ℝ) (D : ℕ) (hX : 1 ≤ X) (hD : (D : ℝ) ≤ 2 * X ^ (1 / 2 - ε))
    (h2 : 2 * Real.log (2 * X) ^ B ≤ X ^ ε) :
    (D : ℝ) ≤ Real.sqrt (2 * X) / Real.log (2 * X) ^ B := by
  have hX0 : 0 < X := by linarith
  have hl : 0 < Real.log (2 * X) := Real.log_pos (by linarith)
  have hP := Real.rpow_pos_of_pos hl B
  have hR := rpow_half_sub_mul_sqrt X ε hX0
  have hE := Real.rpow_pos_of_pos hX0 (1 / 2 - ε)
  have hsq : Real.sqrt X ≤ Real.sqrt (2 * X) := Real.sqrt_le_sqrt (by linarith)
  rw [le_div_iff₀ hP]
  calc (D : ℝ) * Real.log (2 * X) ^ B ≤ 2 * X ^ (1 / 2 - ε) * Real.log (2 * X) ^ B :=
        mul_le_mul_of_nonneg_right hD hP.le
    _ = X ^ (1 / 2 - ε) * (2 * Real.log (2 * X) ^ B) := by ring
    _ ≤ X ^ (1 / 2 - ε) * X ^ ε := mul_le_mul_of_nonneg_left h2 hE.le
    _ = Real.sqrt X := by
        rw [← Real.rpow_add hX0, Real.sqrt_eq_rpow]
        norm_num
    _ ≤ Real.sqrt (2 * X) := hsq

/-- `⌊2x^{1/2−ε}⌋ ⩽ x` once `x ⩾ 4`. -/
theorem floor_level_le (x : ℕ) (ε : ℝ) (hε : 0 < ε) (hx : (4 : ℝ) ≤ x) :
    ⌊2 * (x : ℝ) ^ (1 / 2 - ε)⌋₊ ≤ x := by
  have hX1 : (1 : ℝ) ≤ x := by linarith
  have h1 : (x : ℝ) ^ (1 / 2 - ε) ≤ (x : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  rw [← Real.sqrt_eq_rpow] at h1
  have hs2 : 2 ≤ Real.sqrt x := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hx
  have hss := Real.mul_self_sqrt (show (0 : ℝ) ≤ x by linarith)
  have h2 : 2 * (x : ℝ) ^ (1 / 2 - ε) ≤ x := by nlinarith
  have h3 := Nat.floor_le (show 0 ≤ 2 * (x : ℝ) ^ (1 / 2 - ε) by positivity)
  exact_mod_cast h3.trans h2

/-- **The thresholds**: the five conditions hold for all large `x`. -/
theorem eventually_conditions (A B ε K C : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in Filter.atTop, (4 : ℝ) ≤ x ∧ 2 * Real.log (2 * x) ^ B ≤ (x : ℝ) ^ ε ∧
      24 * K ≤ Real.log x ∧ 384 * Real.log x ^ (A + 1) ≤ (x : ℝ) ^ ε ∧
        144 * C ≤ Real.log x := by
  have h1 : ∀ᶠ X : ℝ in Filter.atTop, 4 ≤ X := Filter.eventually_ge_atTop 4
  have h3 : ∀ᶠ X : ℝ in Filter.atTop, 24 * K ≤ Real.log X :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  have h5 : ∀ᶠ X : ℝ in Filter.atTop, 144 * C ≤ Real.log X :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  have h4 := (isLittleO_log_rpow_rpow_atTop (A + 1) hε).bound
    (by norm_num : (0 : ℝ) < 1 / 384)
  have hc : (0 : ℝ) < 1 / (2 * 2 ^ ε) := by positivity
  have h2' := (isLittleO_log_rpow_rpow_atTop B hε).bound hc
  have h2 : ∀ᶠ X : ℝ in Filter.atTop,
      ‖Real.log (2 * X) ^ B‖ ≤ 1 / (2 * 2 ^ ε) * ‖(2 * X) ^ ε‖ :=
    (Filter.tendsto_id.const_mul_atTop two_pos).eventually h2'
  have hall : ∀ᶠ X : ℝ in Filter.atTop, 4 ≤ X ∧ 2 * Real.log (2 * X) ^ B ≤ X ^ ε ∧
      24 * K ≤ Real.log X ∧ 384 * Real.log X ^ (A + 1) ≤ X ^ ε ∧ 144 * C ≤ Real.log X := by
    filter_upwards [h1, h2, h3, h4, h5] with X hX1 hX2 hX3 hX4 hX5
    have hlx : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
    have hl2x : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hl2x _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
      Real.mul_rpow (by norm_num) (by linarith)] at hX2
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlx _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hX4
    refine ⟨hX1, ?_, hX3, by linarith, hX5⟩
    have h2e : (0 : ℝ) < 2 ^ ε := by positivity
    have : 1 / (2 * 2 ^ ε) * (2 ^ ε * X ^ ε) = X ^ ε / 2 := by
      field_simp
    linarith
  exact (tendsto_natCast_atTop_atTop.eventually hall).mono fun N hN => hN

end Eventual

section Endpoint

/-! ## The endpoint -/

open MoebiusPNT in
/-- **Bombieri–Vinogradov for the Chen sequence, from Siegel–Walfisz.** For every `A > 0`
and `ε > 0`, for all large `x`,
`Σ_{r ⩽ 2x^{1/2−ε}, r odd} |msRemainder x r| ⩽ x/(log x)^A`,
where `msRemainder x r` is the count of primes `p ∈ (x, 2x]` with `r ∣ 2p + 1` minus
`(1/φ(r)) Σ_{x⩽n<2x} 1/log(n + 1)` (`AnalyticObligations.lean`).

**Conditional** on `siegelWalfisz_obligation`, which is not proved here and is
ineffective, so no constant or threshold here is effective. Proof: Theorem 28
(`bombieriVinogradov_of_siegelWalfisz`) at `2x` with saving `A + 1`, the Prime Number
Theorem with log-power error (`pntLogPowerError_of_siegelWalfisz`, `θ`-form at
`A + 2`), and Abel summation; the decomposition is `msRemainder_eq`. This is a standard
use of Bombieri–Vinogradov, not new mathematics, and it says nothing about Sophie
Germain primes by itself. -/
theorem chenRemainder_sum_le_of_siegelWalfisz (h : siegelWalfisz_obligation) :
    ∀ A ε : ℝ, 0 < A → 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
      ∑ r ∈ (Finset.Icc 1 ⌊2 * (x : ℝ) ^ (1 / 2 - ε)⌋₊).filter (fun r => Odd r),
          |msRemainder x r| ≤ x / Real.log x ^ A := by
  intro A ε hA hε
  obtain ⟨B, K, hK, x₁, hBV⟩ := bombieriVinogradov_of_siegelWalfisz h (A + 1) (by linarith)
  obtain ⟨C, hC0, hθ⟩ :=
    theta_form_of_pnt (pntLogPowerError_of_siegelWalfisz h) (A + 2) (by linarith)
  obtain ⟨x₂, hx₂⟩ := Filter.eventually_atTop.mp (eventually_conditions A B ε K C hε)
  refine ⟨max x₁ x₂, fun x hx => ?_⟩
  obtain ⟨c1, c2, c3, c4, c5⟩ := hx₂ x (le_of_max_le_right hx)
  have hx₁ : x₁ ≤ 2 * x := by have := le_of_max_le_left hx; omega
  set X : ℝ := (x : ℝ) with hXdef
  set D := ⌊2 * X ^ (1 / 2 - ε)⌋₊ with hDdef
  have hX0 : 0 < X := by linarith
  have hl4 : 1 ≤ Real.log X := by
    have h4 : Real.log 4 ≤ Real.log X := Real.log_le_log (by norm_num) c1
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have := Real.log_two_gt_d9
    linarith
  have hL0 : 0 < Real.log X := by linarith
  have hLL2 : Real.log X ≤ Real.log (2 * X) := Real.log_le_log hX0 (by linarith)
  have hL2 : Real.log (2 * X) ≤ 2 * Real.log X := by
    rw [Real.log_mul (by norm_num) hX0.ne']
    have : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hDle : (D : ℝ) ≤ 2 * X ^ (1 / 2 - ε) := Nat.floor_le (by positivity)
  have hDx : D ≤ x := floor_level_le x ε hε c1
  have hlogD : Real.log D ≤ Real.log X := by
    rcases Nat.eq_zero_or_pos D with hD0 | hD0
    · rw [hD0, Nat.cast_zero, Real.log_zero]
      exact hL0.le
    · exact Real.log_le_log (by exact_mod_cast hD0) (by rw [hXdef]; exact_mod_cast hDx)
  -- the `θ` bound on `[x, 2x]`
  set M := C * (2 * X) / Real.log X ^ (A + 2) with hMdef
  have hM : ∀ n, x ≤ n → n ≤ x + x → |Chebyshev.theta (n : ℝ) - n| ≤ M := by
    intro n h1 h2
    have hn1 : X ≤ n := by rw [hXdef]; exact_mod_cast h1
    have hn2 : (n : ℝ) ≤ 2 * X := by
      have : (n : ℝ) ≤ ((x + x : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at this
      linarith
    refine (hθ n (by linarith)).trans ?_
    have hlogn : Real.log X ≤ Real.log n := Real.log_le_log hX0 hn1
    have hp1 : Real.log X ^ (A + 2) ≤ Real.log n ^ (A + 2) :=
      Real.rpow_le_rpow hL0.le hlogn (by linarith)
    have hp0 := Real.rpow_pos_of_pos hL0 (A + 2)
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hn2 hC0) hp0 hp1
  have hsum := sum_abs_msRemainder_le x D hDx M hM
  have hbv := hBV (2 * x) hx₁ D (by
    push_cast
    exact bv_level_cond X ε B D (by linarith) hDle c2)
  push_cast at hbv
  have t1 := bound_bv_term K X (Real.log X) (Real.log (2 * X)) A hK.le hX0.le hA.le hL0 hLL2 c3
  have t2 := bound_middle_term X (Real.log X) ε A D (by linarith) hL0 hDle hL2 c4
  have t3 := bound_prime_count_term C X (Real.log X) A D hC0 hX0.le hl4 hlogD c5
  have e : X / (3 * Real.log X ^ A) = X / Real.log X ^ A / 3 := by
    rw [div_div, mul_comm]
  have hbv4 := mul_le_mul_of_nonneg_left hbv (by norm_num : (0 : ℝ) ≤ 4)
  rw [mul_div_assoc] at hbv4
  linarith

end Endpoint

section DivisorWeighted

/-! ## The divisor-weighted form -/

/-- **The trivial bound** `|R(x, r)| ⩽ 6x/φ(r)` for odd `r ⩽ x`. -/
theorem abs_msRemainder_le_trivial (x r : ℕ) (hr : Odd r) (hr1 : 1 ≤ r) (hrx : r ≤ x) :
    |msRemainder x r| ≤ 6 * x / Nat.totient r := by
  have hx1 : 1 ≤ x := le_trans hr1 hrx
  have hr0 : 0 < r := hr1
  have hφ : (0 : ℝ) < Nat.totient r := by exact_mod_cast Nat.totient_pos.mpr hr0
  have hφr : (Nat.totient r : ℝ) ≤ r := by exact_mod_cast Nat.totient_le r
  have hX : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  have hRr : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hrX : (r : ℝ) ≤ x := by exact_mod_cast hrx
  -- the count
  have hsub : (Ico (x + 1) (2 * x + 1)).filter (fun p => p.Prime ∧ r ∣ 2 * p + 1) ⊆
      (range (2 * x + 1)).filter (fun n => Nat.ModEq r n (r / 2)) := by
    intro p hp
    rw [mem_filter, mem_Ico] at hp
    rw [mem_filter, mem_range]
    exact ⟨hp.1.2, (dvd_two_mul_add_one_iff hr p).1 hp.2.2⟩
  have hcnt : (msPrimeAPCount x r : ℝ) ≤ ((2 * x + 1) / r : ℕ) + 1 := by
    have h1 := card_le_card hsub
    rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card (hr := hr0)] at h1
    have h2 : (2 * x + 1) / r + (if r / 2 % r < (2 * x + 1) % r then 1 else 0) ≤
        (2 * x + 1) / r + 1 := by split_ifs <;> omega
    exact_mod_cast (h1.trans h2)
  have hdiv : (((2 * x + 1) / r : ℕ) : ℝ) ≤ (2 * x + 1) / r := by
    have := Nat.cast_div_le (α := ℝ) (m := 2 * x + 1) (n := r)
    push_cast at this
    exact this
  have hcnt2 : (msPrimeAPCount x r : ℝ) ≤ 4 * x / Nat.totient r := by
    have h3 : (2 * (x : ℝ) + 1) / r + 1 ≤ 4 * x / r := by
      rw [div_add_one (by linarith), div_le_div_iff_of_pos_right (by linarith)]
      linarith
    have h4 : 4 * (x : ℝ) / r ≤ 4 * x / Nat.totient r :=
      div_le_div_of_nonneg_left (by positivity) hφ hφr
    linarith
  -- the main term
  have hLW0 : 0 ≤ msLogWeightSum x := by
    rw [msLogWeightSum_eq]
    exact sum_nonneg fun n _ => invLog_nonneg n
  have hLW : msLogWeightSum x ≤ 2 * x := by
    rw [msLogWeightSum_eq]
    calc ∑ n ∈ Ioc x (2 * x), invLog n ≤ ∑ n ∈ Ioc x (2 * x), (2 : ℝ) :=
          sum_le_sum fun n hn => invLog_le_two (by rw [mem_Ioc] at hn; omega)
      _ = 2 * x := by
          rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, show 2 * x - x = x by omega]
          ring
  have hcnt0 : (0 : ℝ) ≤ msPrimeAPCount x r := Nat.cast_nonneg _
  have hmain0 : 0 ≤ 1 / (Nat.totient r : ℝ) * msLogWeightSum x := by positivity
  have hmain : 1 / (Nat.totient r : ℝ) * msLogWeightSum x ≤ 2 * x / Nat.totient r := by
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hLW hφ.le
  rw [msRemainder, abs_le]
  have e : 6 * (x : ℝ) / Nat.totient r = 4 * x / Nat.totient r + 2 * x / Nat.totient r := by
    ring
  constructor <;> linarith

/-- `Σ_{m⩽N} τ(m)²/m ⩽ (1 + log N)⁴` — the inner step of `sum_tau_sq_le`, as a lemma. -/
theorem sum_tau_sq_div_le (N : ℕ) :
    ∑ m ∈ Icc 1 N, ((Nat.divisors m).card : ℝ) ^ 2 / m ≤ (1 + Real.log N) ^ 4 := by
  rcases Nat.eq_zero_or_pos N with (rfl | hN)
  · simp
  have hlognn : 0 ≤ 1 + Real.log (N : ℝ) := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have := Real.log_nonneg hN1
    linarith
  have hexpand : ∀ m ∈ Icc 1 N, ((Nat.divisors m).card : ℝ) ^ 2 / m =
      ∑ a ∈ m.divisors, ((Nat.divisors m).card : ℝ) / m := by
    intro m hm
    rw [mem_Icc] at hm
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [sum_const, nsmul_eq_mul]
    field_simp
  rw [sum_congr rfl hexpand]
  rw [sum_icc_sum_divisors_swap₂ N (fun m a => ((Nat.divisors m).card : ℝ) / m)]
  have hpoint : ∀ a ∈ Icc 1 N, ∀ b ∈ Icc 1 (N / a),
      ((Nat.divisors (a * b)).card : ℝ) / ((a * b : ℕ) : ℝ) ≤
        ((Nat.divisors a).card : ℝ) / a * (((Nat.divisors b).card : ℝ) / b) := by
    intro a ha b hb
    rw [mem_Icc] at ha hb
    have hsubR : ((Nat.divisors (a * b)).card : ℝ) ≤
        ((Nat.divisors a).card : ℝ) * (Nat.divisors b).card := by exact_mod_cast tau_mul_le a b
    push_cast at hsubR ⊢
    rw [_root_.div_mul_div_comm]
    gcongr
  have hfact : ∀ a ∈ Icc 1 N,
      ∑ b ∈ Icc 1 (N / a), ((Nat.divisors (a * b)).card : ℝ) / ((a * b : ℕ) : ℝ) ≤
        ((Nat.divisors a).card : ℝ) / a * (1 + Real.log N) ^ 2 := by
    intro a ha
    rw [mem_Icc] at ha
    calc ∑ b ∈ Icc 1 (N / a), ((Nat.divisors (a * b)).card : ℝ) / ((a * b : ℕ) : ℝ)
        ≤ ∑ b ∈ Icc 1 (N / a),
            ((Nat.divisors a).card : ℝ) / a * (((Nat.divisors b).card : ℝ) / b) :=
          sum_le_sum (fun b hb => hpoint a (mem_Icc.mpr ha) b hb)
      _ = ((Nat.divisors a).card : ℝ) / a *
            ∑ b ∈ Icc 1 (N / a), ((Nat.divisors b).card : ℝ) / b := by
          rw [mul_sum]
      _ ≤ ((Nat.divisors a).card : ℝ) / a * (1 + Real.log N) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hNa1 : 1 ≤ N / a := Nat.div_pos ha.2 ha.1
          have hb := sum_tau_div_le_one_add_log_sq (N / a)
          have hle : ((N / a : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_le_self N a
          have hpos : (0 : ℝ) < ((N / a : ℕ) : ℝ) := by exact_mod_cast hNa1
          have hlog := Real.log_le_log hpos hle
          have hs0 : 0 ≤ 1 + Real.log ((N / a : ℕ) : ℝ) := by
            have hN1 : (1 : ℝ) ≤ ((N / a : ℕ) : ℝ) := by exact_mod_cast hNa1
            have := Real.log_nonneg hN1
            linarith
          have hs1 : 1 + Real.log ((N / a : ℕ) : ℝ) ≤ 1 + Real.log N := by linarith [hlog]
          have hsq : (1 + Real.log ((N / a : ℕ) : ℝ)) ^ 2 ≤ (1 + Real.log N) ^ 2 := by
            nlinarith [mul_le_mul hs1 hs1 hs0 hlognn]
          exact hb.trans hsq
  calc ∑ a ∈ Icc 1 N,
        ∑ b ∈ Icc 1 (N / a), ((Nat.divisors (a * b)).card : ℝ) / ((a * b : ℕ) : ℝ)
      ≤ ∑ a ∈ Icc 1 N, ((Nat.divisors a).card : ℝ) / a * (1 + Real.log N) ^ 2 :=
        sum_le_sum hfact
    _ = (1 + Real.log N) ^ 2 * ∑ a ∈ Icc 1 N, ((Nat.divisors a).card : ℝ) / a := by
        rw [← sum_mul]; ring
    _ ≤ (1 + Real.log N) ^ 2 * (1 + Real.log N) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact sum_tau_div_le_one_add_log_sq N
    _ = (1 + Real.log N) ^ 4 := by ring

/-- The pointwise step of `sum_tau_sq_div_totient_le`. -/
theorem tau_sq_point (k t : ℕ) (hk : 1 ≤ k) (ht : 1 ≤ t) :
    ((Nat.divisors (k * t)).card : ℝ) ^ 2 / ((k * t : ℕ) : ℝ) *
        ((((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 / (Nat.totient k : ℝ)) ≤
      ((Nat.divisors k).card : ℝ) / (Nat.totient k : ℝ) *
        (((Nat.divisors t).card : ℝ) ^ 2 / t) := by
  have habc : ((Nat.divisors (k * t)).card : ℝ) ≤
      ((Nat.divisors k).card : ℝ) * ((Nat.divisors t).card : ℝ) := by
    exact_mod_cast tau_mul_le k t
  have hbk : ((Nat.divisors k).card : ℝ) ≤ k := by
    exact_mod_cast divisors_card_le_self k (by omega)
  set a : ℝ := ((Nat.divisors (k * t)).card : ℝ)
  set b : ℝ := ((Nat.divisors k).card : ℝ)
  set c : ℝ := ((Nat.divisors t).card : ℝ)
  set m : ℝ := (((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2
  have hφ : (0 : ℝ) < Nat.totient k := by exact_mod_cast Nat.totient_pos.mpr hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have ha0 : 0 ≤ a := Nat.cast_nonneg _
  have hb0 : 0 ≤ b := Nat.cast_nonneg _
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hm0 : 0 ≤ m := sq_nonneg _
  have hm1 : m ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have ha2 : a ^ 2 ≤ b ^ 2 * c ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ ha0 habc 2
  have hb2 : b ^ 2 ≤ b * k := by nlinarith
  have key : a ^ 2 * m ≤ b * k * c ^ 2 := by
    have h1 : a ^ 2 * m ≤ a ^ 2 := by nlinarith [sq_nonneg a]
    have h2 : b ^ 2 * c ^ 2 ≤ b * k * c ^ 2 := mul_le_mul_of_nonneg_right hb2 (sq_nonneg c)
    linarith
  push_cast
  rw [div_mul_div_comm, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_right key (by positivity : (0 : ℝ) ≤ Nat.totient k * t)
  nlinarith

/-- **`Σ_{r⩽X} τ(r)²/φ(r) ⩽ e(1 + log X)⁷`**: `r/φ(r) = Σ_{k∣r} μ(k)²/φ(k)`, the swap,
`τ(kt) ⩽ τ(k)τ(t)`, `τ(k) ⩽ k`, then `Σ τ(t)²/t` and `Σ τ(k)/φ(k)`. -/
theorem sum_tau_sq_div_totient_le (X : ℕ) :
    ∑ r ∈ Icc 1 X, ((Nat.divisors r).card : ℝ) ^ 2 / (Nat.totient r : ℝ) ≤
      Real.exp 1 * (1 + Real.log X) ^ 7 := by
  rcases Nat.eq_zero_or_pos X with (rfl | hX)
  · simp
    positivity
  have hlognn : 0 ≤ 1 + Real.log (X : ℝ) := by
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have := Real.log_nonneg hX1
    linarith
  set F : ℕ → ℕ → ℝ := fun r k => ((Nat.divisors r).card : ℝ) ^ 2 / (r : ℝ) *
    ((((ArithmeticFunction.moebius k : ℤ) : ℝ)) ^ 2 / (Nat.totient k : ℝ)) with hF
  have hstep : ∀ r ∈ Icc 1 X, ((Nat.divisors r).card : ℝ) ^ 2 / (Nat.totient r : ℝ) =
      ∑ k ∈ r.divisors, F r k := by
    intro r hr
    rw [mem_Icc] at hr
    simp only [hF]
    rw [← mul_sum, ← real_div_totient_eq_sum_sq_moebius r (by omega)]
    have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hφ : (Nat.totient r : ℝ) ≠ 0 := by
      have := Nat.totient_pos.mpr (show 0 < r by omega)
      positivity
    field_simp
  rw [sum_congr rfl hstep, sum_icc_sum_divisors_swap₂ X F]
  have hfact : ∀ k ∈ Icc 1 X, ∑ t ∈ Icc 1 (X / k), F (k * t) k ≤
      ((Nat.divisors k).card : ℝ) / (Nat.totient k : ℝ) * (1 + Real.log X) ^ 4 := by
    intro k hk
    rw [mem_Icc] at hk
    have hXk1 : 1 ≤ X / k := Nat.div_pos hk.2 hk.1
    calc ∑ t ∈ Icc 1 (X / k), F (k * t) k
        ≤ ∑ t ∈ Icc 1 (X / k), ((Nat.divisors k).card : ℝ) / (Nat.totient k : ℝ) *
            (((Nat.divisors t).card : ℝ) ^ 2 / t) := by
          refine sum_le_sum fun t ht => ?_
          rw [mem_Icc] at ht
          exact tau_sq_point k t hk.1 ht.1
      _ = ((Nat.divisors k).card : ℝ) / (Nat.totient k : ℝ) *
            ∑ t ∈ Icc 1 (X / k), ((Nat.divisors t).card : ℝ) ^ 2 / t := by rw [mul_sum]
      _ ≤ ((Nat.divisors k).card : ℝ) / (Nat.totient k : ℝ) * (1 + Real.log X) ^ 4 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hle : ((X / k : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.div_le_self X k
          have hpos : (0 : ℝ) < ((X / k : ℕ) : ℝ) := by exact_mod_cast hXk1
          have hlog := Real.log_le_log hpos hle
          have hs0 : 0 ≤ 1 + Real.log ((X / k : ℕ) : ℝ) := by
            have hX1 : (1 : ℝ) ≤ ((X / k : ℕ) : ℝ) := by exact_mod_cast hXk1
            have := Real.log_nonneg hX1
            linarith
          have hs1 : 1 + Real.log ((X / k : ℕ) : ℝ) ≤ 1 + Real.log X := by linarith [hlog]
          exact (sum_tau_sq_div_le (X / k)).trans (pow_le_pow_left₀ hs0 hs1 4)
  calc ∑ k ∈ Icc 1 X, ∑ t ∈ Icc 1 (X / k), F (k * t) k
      ≤ ∑ k ∈ Icc 1 X, ((Nat.divisors k).card : ℝ) / (Nat.totient k : ℝ) *
          (1 + Real.log X) ^ 4 := sum_le_sum hfact
    _ = (1 + Real.log X) ^ 4 *
          ∑ k ∈ Icc 1 X, ((Nat.divisors k).card : ℝ) / (Nat.totient k : ℝ) := by
        rw [← sum_mul]; ring
    _ ≤ (1 + Real.log X) ^ 4 * (Real.exp 1 * (1 + Real.log X) ^ 3) :=
        mul_le_mul_of_nonneg_left (sum_tau_div_totient_le X) (by positivity)
    _ = Real.exp 1 * (1 + Real.log X) ^ 7 := by ring

end DivisorWeighted

section DivisorWeightedEndpoint

/-- Closing the Cauchy–Schwarz square. -/
theorem close_square (W Y Z X L P : ℝ) (hW : 0 ≤ W) (hX : 0 ≤ X) (hP : 0 < P)
    (hL : 2100 ≤ L) (hsq : W ^ 2 ≤ Y * Z) (hZ0 : 0 ≤ Z)
    (hY : Y ≤ 6 * X * (Real.exp 1 * (2 * L) ^ 7)) (hZ : Z ≤ X / (P * P * L ^ 8)) :
    W ≤ X / P := by
  have hL0 : 0 < L := by linarith
  have he := Real.exp_one_lt_d9
  have h1 : Y * Z ≤ (6 * X * (Real.exp 1 * (2 * L) ^ 7)) * (X / (P * P * L ^ 8)) :=
    mul_le_mul hY hZ hZ0 (by positivity)
  have h2 : (6 * X * (Real.exp 1 * (2 * L) ^ 7)) * (X / (P * P * L ^ 8)) ≤ (X / P) ^ 2 := by
    rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have hQ : 0 ≤ X ^ 2 * P ^ 2 * L ^ 7 := by positivity
    have e1 : 6 * X * (Real.exp 1 * (2 * L) ^ 7) * X * P ^ 2 =
        768 * Real.exp 1 * (X ^ 2 * P ^ 2 * L ^ 7) := by ring
    have e2 : X ^ 2 * (P * P * L ^ 8) = L * (X ^ 2 * P ^ 2 * L ^ 7) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right (by linarith) hQ
  exact (sq_le_sq₀ hW (by positivity)).1 (hsq.trans (h1.trans h2))

open MoebiusPNT in
/-- **The divisor-weighted form, from Siegel–Walfisz.** For every `A, ε > 0`, for all large
`x`, every set `S` of odd moduli up to `2x^{1/2−ε}` and every coefficient system with
`|c_r| ⩽ τ(r)` on `S`: `|Σ_{r∈S} c_r R(x, r)| ⩽ x/(log x)^A`. Proof: Cauchy–Schwarz
`(Σ τ|R|)² ⩽ (Σ τ²|R|)(Σ |R|)`, the trivial bound `|R| ⩽ 6x/φ(r)`,
`Σ τ²/φ ⩽ e(1 + log)⁷`, and `chenRemainder_sum_le_of_siegelWalfisz` with saving
`2A + 8`. **Conditional** on `siegelWalfisz_obligation` (not proved here; ineffective). -/
theorem divisorWeighted_remainder_le_of_siegelWalfisz (h : siegelWalfisz_obligation) :
    ∀ A ε : ℝ, 0 < A → 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
      ∀ (S : Finset ℕ) (c : ℕ → ℝ),
        S ⊆ (Finset.Icc 1 ⌊2 * (x : ℝ) ^ (1 / 2 - ε)⌋₊).filter (fun r => Odd r) →
        (∀ r ∈ S, |c r| ≤ ((Nat.divisors r).card : ℝ)) →
          |∑ r ∈ S, c r * msRemainder x r| ≤ x / Real.log x ^ A := by
  intro A ε hA hε
  obtain ⟨x₁, hx₁⟩ := chenRemainder_sum_le_of_siegelWalfisz h (A + A + 8) ε (by linarith) hε
  have hev : ∀ᶠ x : ℕ in Filter.atTop, (4 : ℝ) ≤ x ∧ (2100 : ℝ) ≤ Real.log x := by
    have h1 : ∀ᶠ X : ℝ in Filter.atTop, 4 ≤ X ∧ 2100 ≤ Real.log X :=
      (Filter.eventually_ge_atTop 4).and (Real.tendsto_log_atTop.eventually_ge_atTop _)
    exact tendsto_natCast_atTop_atTop.eventually h1
  obtain ⟨x₂, hx₂⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max x₁ x₂, fun x hx S c hS hc => ?_⟩
  obtain ⟨c1, c2⟩ := hx₂ x (le_of_max_le_right hx)
  have hsum := hx₁ x (le_of_max_le_left hx)
  have hDx := floor_level_le x ε hε c1
  set D := ⌊2 * (x : ℝ) ^ (1 / 2 - ε)⌋₊ with hDdef
  set T := (Icc 1 D).filter (fun r => Odd r) with hTdef
  set L := Real.log x with hLdef
  have hX0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hL0 : 0 < L := by linarith
  have hR : ∀ r ∈ T, |msRemainder x r| ≤ 6 * x / Nat.totient r := fun r hr => by
    rw [hTdef, mem_filter, mem_Icc] at hr
    exact abs_msRemainder_le_trivial x r hr.2 hr.1.1 (by omega)
  set W := ∑ r ∈ S, ((Nat.divisors r).card : ℝ) * |msRemainder x r| with hWdef
  have hW0 : 0 ≤ W := sum_nonneg fun r _ => by positivity
  have h1 : |∑ r ∈ S, c r * msRemainder x r| ≤ W := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hc r hr) (abs_nonneg _)
  have hsq : W ^ 2 ≤ (∑ r ∈ S, ((Nat.divisors r).card : ℝ) ^ 2 * |msRemainder x r|) *
      ∑ r ∈ S, |msRemainder x r| :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun r _ => by positivity)
      (fun r _ => abs_nonneg _) (fun r _ => le_of_eq (by ring))
  have hlogD : 0 ≤ 1 + Real.log D ∧ 1 + Real.log D ≤ 2 * L := by
    rcases Nat.eq_zero_or_pos D with hD0 | hD0
    · rw [hD0, Nat.cast_zero, Real.log_zero]
      constructor <;> linarith
    · have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD0
      have := Real.log_nonneg hD1
      have := Real.log_le_log (by linarith) (show (D : ℝ) ≤ x by exact_mod_cast hDx)
      constructor <;> linarith
  have hY : ∑ r ∈ S, ((Nat.divisors r).card : ℝ) ^ 2 * |msRemainder x r| ≤
      6 * x * (Real.exp 1 * (2 * L) ^ 7) := by
    calc ∑ r ∈ S, ((Nat.divisors r).card : ℝ) ^ 2 * |msRemainder x r|
        ≤ ∑ r ∈ T, ((Nat.divisors r).card : ℝ) ^ 2 * |msRemainder x r| :=
          sum_le_sum_of_subset_of_nonneg hS fun r _ _ => by positivity
      _ ≤ ∑ r ∈ T, 6 * x * (((Nat.divisors r).card : ℝ) ^ 2 / Nat.totient r) := by
          refine sum_le_sum fun r hr => ?_
          have := mul_le_mul_of_nonneg_left (hR r hr)
            (sq_nonneg ((Nat.divisors r).card : ℝ))
          calc ((Nat.divisors r).card : ℝ) ^ 2 * |msRemainder x r|
              ≤ ((Nat.divisors r).card : ℝ) ^ 2 * (6 * x / Nat.totient r) := this
            _ = 6 * x * (((Nat.divisors r).card : ℝ) ^ 2 / Nat.totient r) := by ring
      _ = 6 * x * ∑ r ∈ T, ((Nat.divisors r).card : ℝ) ^ 2 / Nat.totient r := by
          rw [mul_sum]
      _ ≤ 6 * x * ∑ r ∈ Icc 1 D, ((Nat.divisors r).card : ℝ) ^ 2 / Nat.totient r := by
          refine mul_le_mul_of_nonneg_left
            (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun r _ _ => by positivity)
            (by positivity)
      _ ≤ 6 * x * (Real.exp 1 * (1 + Real.log D) ^ 7) :=
          mul_le_mul_of_nonneg_left (sum_tau_sq_div_totient_le D) (by positivity)
      _ ≤ 6 * x * (Real.exp 1 * (2 * L) ^ 7) := by
          gcongr
          exact hlogD.2
  have hpow : L ^ (A + A + 8) = L ^ A * L ^ A * L ^ 8 := by
    rw [Real.rpow_add hL0, Real.rpow_add hL0]
    congr 1
    exact_mod_cast Real.rpow_natCast L 8
  have hZ : ∑ r ∈ S, |msRemainder x r| ≤ x / (L ^ A * L ^ A * L ^ 8) := by
    rw [← hpow]
    exact (sum_le_sum_of_subset_of_nonneg hS fun r _ _ => abs_nonneg _).trans hsum
  exact h1.trans (close_square W _ _ x L (L ^ A) hW0 hX0 (Real.rpow_pos_of_pos hL0 A) c2
    hsq (sum_nonneg fun r _ => abs_nonneg _) hY hZ)

end DivisorWeightedEndpoint

section Regroup

/-! ## Bilinear sums grouped by `d = mn` -/

theorem if_neg_of {c : Prop} [Decidable c] {a : ℝ} (hc : ¬ c) : (if c then a else 0) = 0 := by
  simp [hc]

theorem abs_mul_le_one_of {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a| * |b| ≤ 1 := by
  calc |a| * |b| ≤ 1 * 1 := mul_le_mul ha hb (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem odd_pos {d : ℕ} (hd : Odd d) : 1 ≤ d := by
  obtain ⟨k, rfl⟩ := hd
  omega

/-- **The regrouping**: a bilinear remainder sum with 1-bounded coefficients and `MN ⩽ D`
is `Σ_{d⩽D, d odd} c_d R(x, d)` with `|c_d| ⩽ τ(d)`. -/
theorem msBilinearRemSum_regroup (x : ℕ) (α β : ℕ → ℝ) (M N D : ℕ) (hα : ∀ m, |α m| ≤ 1)
    (hβ : ∀ n, |β n| ≤ 1) (hMN : M * N ≤ D) :
    ∃ c : ℕ → ℝ, (∀ d, |c d| ≤ ((Nat.divisors d).card : ℝ)) ∧
      msBilinearRemSum x α β M N =
        ∑ d ∈ (Icc 1 D).filter (fun d => Odd d), c d * msRemainder x d := by
  classical
  set P := range (M + 1) ×ˢ range (N + 1) with hP
  set w : ℕ × ℕ → ℝ := fun p =>
    if Odd (p.1 * p.2) ∧ Squarefree (p.1 * p.2) then α p.1 * β p.2 else 0 with hw
  have hw1 : ∀ p, |w p| ≤ 1 := by
    intro p
    simp only [hw]
    split_ifs
    · rw [abs_mul]
      exact abs_mul_le_one_of (hα _) (hβ _)
    · simp
  refine ⟨fun d => ∑ p ∈ P.filter (fun p => p.1 * p.2 = d), w p, ?_, ?_⟩
  · intro d
    by_cases hd : Odd d ∧ Squarefree d
    · have hd0 : d ≠ 0 := by have := odd_pos hd.1; omega
      have hcard : (P.filter (fun p => p.1 * p.2 = d)).card ≤ (Nat.divisors d).card := by
        refine card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p hp q hq hpq => ?_)
        · rw [mem_coe, mem_filter] at hp
          rw [mem_coe, Nat.mem_divisors]
          exact ⟨⟨p.2, hp.2.symm⟩, hd0⟩
        · rw [mem_coe, mem_filter] at hp hq
          have hp0 : p.1 ≠ 0 := by
            rintro h0
            rw [h0, zero_mul] at hp
            exact hd0 hp.2.symm
          have h2 : p.2 = q.2 := by
            have : p.1 * p.2 = p.1 * q.2 := by rw [hp.2, hpq, hq.2]
            exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp0) this
          exact Prod.ext hpq h2
      calc |∑ p ∈ P.filter (fun p => p.1 * p.2 = d), w p|
          ≤ ∑ p ∈ P.filter (fun p => p.1 * p.2 = d), |w p| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ P.filter (fun p => p.1 * p.2 = d), (1 : ℝ) := sum_le_sum fun p _ => hw1 p
        _ = ((P.filter (fun p => p.1 * p.2 = d)).card : ℝ) := by simp
        _ ≤ ((Nat.divisors d).card : ℝ) := by exact_mod_cast hcard
    · have h0 : ∑ p ∈ P.filter (fun p => p.1 * p.2 = d), w p = 0 := by
        refine sum_eq_zero fun p hp => ?_
        rw [mem_filter] at hp
        simp only [hw, hp.2]
        exact if_neg_of hd
      beta_reduce
      rw [h0, abs_zero]
      exact Nat.cast_nonneg _
  · have hmaps : ∀ p ∈ P, p.1 * p.2 ∈ range (D + 1) := by
      intro p hp
      rw [hP, mem_product, mem_range, mem_range] at hp
      rw [mem_range]
      have := Nat.mul_le_mul (Nat.lt_succ_iff.1 hp.1) (Nat.lt_succ_iff.1 hp.2)
      omega
    have hF : ∀ p : ℕ × ℕ, (if Odd (p.1 * p.2) ∧ Squarefree (p.1 * p.2) then
        α p.1 * β p.2 * msRemainder x (p.1 * p.2) else 0) = w p * msRemainder x (p.1 * p.2) := by
      intro p
      simp only [hw]
      split_ifs <;> ring
    unfold msBilinearRemSum
    rw [← Finset.sum_product' (range (M + 1)) (range (N + 1)) (fun m n =>
      if Odd (m * n) ∧ Squarefree (m * n) then α m * β n * msRemainder x (m * n) else 0)]
    rw [← hP, ← Finset.sum_fiberwise_of_maps_to hmaps]
    have hinner : ∀ d ∈ range (D + 1),
        ∑ p ∈ P.filter (fun p => p.1 * p.2 = d), (if Odd (p.1 * p.2) ∧ Squarefree (p.1 * p.2)
          then α p.1 * β p.2 * msRemainder x (p.1 * p.2) else 0) =
        (∑ p ∈ P.filter (fun p => p.1 * p.2 = d), w p) * msRemainder x d := by
      intro d _
      rw [sum_mul]
      refine sum_congr rfl fun p hp => ?_
      rw [mem_filter] at hp
      rw [hF p, hp.2]
    rw [sum_congr rfl hinner]
    symm
    refine sum_subset (fun d hd => ?_) (fun d hd hdn => ?_)
    · rw [mem_filter, mem_Icc] at hd
      rw [mem_range]
      omega
    · have hodd : ¬ Odd d := by
        intro ho
        apply hdn
        rw [mem_range] at hd
        rw [mem_filter, mem_Icc]
        exact ⟨⟨odd_pos ho, by omega⟩, ho⟩
      have h0 : ∑ p ∈ P.filter (fun p => p.1 * p.2 = d), w p = 0 := by
        refine sum_eq_zero fun p hp => ?_
        rw [mem_filter] at hp
        simp only [hw, hp.2]
        split_ifs with hh
        · exact absurd hh.1 hodd
        · rfl
      beta_reduce
      rw [h0, zero_mul]

end Regroup

section Reductions

/-! ## The three Chen distribution obligations from Siegel–Walfisz -/

theorem one_le_card_divisors {r : ℕ} (hr : 1 ≤ r) : (1 : ℝ) ≤ ((Nat.divisors r).card : ℝ) := by
  have : 0 < (Nat.divisors r).card := card_pos.2 ⟨1, Nat.one_mem_divisors.2 (by omega)⟩
  exact_mod_cast this

theorem rpow_ten_eq (y : ℝ) : y ^ (10 : ℝ) = y ^ (10 : ℕ) := by
  exact_mod_cast Real.rpow_natCast y 10

/-- The moduli of `msWeightedRemSum` at level `R ⩽ 2x^{1/2−ε}` lie in the range of
`divisorWeighted_remainder_le_of_siegelWalfisz`. -/
theorem weightedRem_support_subset (x : ℕ) (ε R : ℝ) (hR : R ≤ 2 * (x : ℝ) ^ (1 / 2 - ε)) :
    (range (⌊R⌋₊ + 1)).filter (fun r => Odd r ∧ Squarefree r) ⊆
      (Icc 1 ⌊2 * (x : ℝ) ^ (1 / 2 - ε)⌋₊).filter (fun r => Odd r) := by
  intro r hr
  rw [mem_filter, mem_range] at hr
  rw [mem_filter, mem_Icc]
  refine ⟨⟨odd_pos hr.2.1, ?_⟩, hr.2.1⟩
  exact (Nat.lt_succ_iff.1 hr.1).trans (Nat.floor_le_floor hR)

/-- **`wellFactorableBV_obligation` from Siegel–Walfisz.** Both parts are instances of the
divisor-weighted form: in part (1) `|λ(r)| ⩽ 1`; in part (2) the convolution coefficient
`Σ_{m∣r} 1_{p∈[P,P')}(m) λ'(r/m)` is at most `τ(r)`, since `λ'` is 1-bounded up to its
level and vanishes beyond it (`wellFactorable_support`; the level `x^{1/2−ε}/P` is at least
`1`). **Conditional** on `siegelWalfisz_obligation`; `wellFactorableBV_obligation` is
reduced, not proved, and stays registered and frozen. -/
theorem wellFactorableBV_of_siegelWalfisz (h : siegelWalfisz_obligation) :
    wellFactorableBV_obligation := by
  intro ε hε _hε10
  obtain ⟨x₀, hx₀⟩ := divisorWeighted_remainder_le_of_siegelWalfisz h 10 ε (by norm_num) hε
  refine ⟨max x₀ 1, fun x hx => ?_⟩
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast le_of_max_le_right hx
  have hR0 : 0 ≤ (x : ℝ) ^ (1 / 2 - ε) := Real.rpow_nonneg (by linarith) _
  have key := hx₀ x (le_of_max_le_left hx)
  rw [rpow_ten_eq] at key
  constructor
  · intro lam hlam
    refine key _ lam (weightedRem_support_subset x ε _ (by linarith)) fun r hr => ?_
    rw [mem_filter, mem_range] at hr
    have hrR : (r : ℝ) ≤ (x : ℝ) ^ (1 / 2 - ε) :=
      (Nat.le_floor_iff hR0).1 (Nat.lt_succ_iff.1 hr.1)
    exact (hlam.2 r hrR).trans (one_le_card_divisors (odd_pos hr.2.1))
  · intro P P' _h1 _h2 h3 h4 lam' hlam'
    have hP0 : 0 < P := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) h3
    have hexp : (x : ℝ) ^ (1 / 3 - ε) ≤ (x : ℝ) ^ (1 / 2 - ε) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hR1 : 1 ≤ (x : ℝ) ^ (1 / 2 - ε) / P := by
      rw [le_div_iff₀ hP0]
      linarith
    refine key _ _ (weightedRem_support_subset x ε _ le_rfl) fun r hr => ?_
    rw [mem_filter, mem_range] at hr
    have hr1 := odd_pos hr.2.1
    unfold dirichletConv
    calc |∑ m ∈ r.divisors, primeRangeIndicator P P' m * lam' (r / m)|
        ≤ ∑ m ∈ r.divisors, |primeRangeIndicator P P' m * lam' (r / m)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ r.divisors, (1 : ℝ) := by
          refine sum_le_sum fun m hm => ?_
          rw [Nat.mem_divisors] at hm
          have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm.1 (by omega)
          have hd1 : 1 ≤ r / m := Nat.div_pos (Nat.le_of_dvd (by omega) hm.1) hm0
          have hind : |primeRangeIndicator P P' m| ≤ 1 := by
            unfold primeRangeIndicator
            split_ifs <;> simp
          have hlam1 : |lam' (r / m)| ≤ 1 := by
            by_cases hle : ((r / m : ℕ) : ℝ) ≤ (x : ℝ) ^ (1 / 2 - ε) / P
            · exact hlam'.2 _ hle
            · rw [wellFactorable_support hlam'.1 hR1 hd1 (lt_of_not_ge hle), abs_zero]
              exact zero_le_one
          rw [abs_mul]
          exact abs_mul_le_one_of hind hlam1
      _ = ((Nat.divisors r).card : ℝ) := by simp

/-- **`typeI_obligation` from Siegel–Walfisz**: group by `d = mn` (`msBilinearRemSum_regroup`,
coefficient at most `τ(d)`), then the divisor-weighted form. The support condition on `α`
is not needed. **Conditional** on `siegelWalfisz_obligation`; `typeI_obligation` is reduced,
not proved, and stays registered and frozen. -/
theorem typeI_of_siegelWalfisz (h : siegelWalfisz_obligation) : typeI_obligation := by
  intro ε hε _hε10
  obtain ⟨x₀, hx₀⟩ := divisorWeighted_remainder_le_of_siegelWalfisz h 10 ε (by norm_num) hε
  refine ⟨x₀, fun x hx M N hMN α hα _ => ?_⟩
  have key := hx₀ x hx
  rw [rpow_ten_eq] at key
  have hR0 : 0 ≤ (x : ℝ) ^ (1 / 2 - ε) := Real.rpow_nonneg (Nat.cast_nonneg x) _
  have hD : M * N ≤ ⌊2 * (x : ℝ) ^ (1 / 2 - ε)⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith
  obtain ⟨c, hc, heq⟩ := msBilinearRemSum_regroup x α (fun _ => 1) M N _ hα (fun _ => by simp) hD
  rw [heq]
  exact key _ c subset_rfl fun r _ => hc r

/-- **`typeII_obligation` from Siegel–Walfisz**: as for type I; neither the edge conditions
`x^δ ⩽ M, N` nor the supports are needed. **Conditional** on `siegelWalfisz_obligation`;
`typeII_obligation` is reduced, not proved, and stays registered and frozen. -/
theorem typeII_of_siegelWalfisz (h : siegelWalfisz_obligation) : typeII_obligation := by
  intro ε δ hε _hε10 _hδ _hδ10
  obtain ⟨x₀, hx₀⟩ := divisorWeighted_remainder_le_of_siegelWalfisz h 10 ε (by norm_num) hε
  refine ⟨x₀, fun x hx M N hMN _ _ α β hα hβ _ _ => ?_⟩
  have key := hx₀ x hx
  rw [rpow_ten_eq] at key
  have hR0 : 0 ≤ (x : ℝ) ^ (1 / 2 - ε) := Real.rpow_nonneg (Nat.cast_nonneg x) _
  have hD : M * N ≤ ⌊2 * (x : ℝ) ^ (1 / 2 - ε)⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith
  obtain ⟨c, hc, heq⟩ := msBilinearRemSum_regroup x α β M N _ hα hβ hD
  rw [heq]
  exact key _ c subset_rfl fun r _ => hc r

end Reductions

section ChenEndpoint

/-! ## The Chen chain re-anchored at Siegel–Walfisz -/

/-- **The Chen distribution inputs, three of four from Siegel–Walfisz.** -/
theorem chenDistributionInputs_of_siegelWalfisz (hSW : siegelWalfisz_obligation)
    (hAP : almostPrimeDistribution_obligation) (hNC : nonConcentration_obligation) :
    ChenDistributionInputs :=
  ⟨wellFactorableBV_of_siegelWalfisz hSW, hAP, hNC, typeII_of_siegelWalfisz hSW⟩

/-- **The Chen-type conclusion for `2p + 1`, re-anchored at Siegel–Walfisz.** For every
`P₀` there is a prime `p > P₀` with `2p + 1` a product of at most two primes — **conditional
on four named hypotheses**, none proved in this project:
- `siegelWalfisz_obligation` (ineffective; it now supplies `wellFactorableBV_obligation`
  and `typeII_obligation`, through Bombieri–Vinogradov for the Chen sequence);
- `almostPrimeDistribution_obligation` ([MS2017] Hypothesis 6.3(2), the switched sums);
- `nonConcentration_obligation` ([MS2017] Hypothesis 6.3(3));
- `chenL3MissingSpan`: the linear sieve with well-factorable remainder at the Chen
  instance, with its constants ([MS2017] Lemma A.1 and Appendix A).

No positive Chen-weighted count is proved here: the positivity lives entirely inside
`chenL3MissingSpan`. Chen's theorem for `p + 2` and its `2p + 1` analogue are known
theorems; this is a formalisation of their conditional structure, not evidence about
Sophie Germain primes, and the Brun survivor lower bound remains the project's only
unconditional lower-bound result. -/
theorem exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz_and_gap
    (hSW : siegelWalfisz_obligation) (hAP : almostPrimeDistribution_obligation)
    (hNC : nonConcentration_obligation) (hgap : chenL3MissingSpan) (P₀ : ℕ) :
    ∃ p : ℕ, P₀ < p ∧ p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) :=
  exists_prime_almostPrime_two_mul_add_one_of_L4_and_gap
    (chenDistributionInputs_of_siegelWalfisz hSW hAP hNC) hgap P₀

end ChenEndpoint

end ChenDistribution

end

end PsiQ2
