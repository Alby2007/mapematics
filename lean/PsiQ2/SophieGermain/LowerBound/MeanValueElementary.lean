import PsiQ2.SophieGermain.LowerBound.MoebiusProgressions
import PsiQ2.SophieGermain.LowerBound.BrunMertensRefined

/-!
# Theorem 13.2, part 1: `Λ_f`, `τ_f`, Exercise 14.8 and the case `κ = 0` (Brief 69)

Koukoulopoulos (GSM 203), §14.1 (book pages 143–145) and Exercise 14.8
(book page 155). The source extraction is `docs/sg_character_large_sieve.md`
§26.1–§26.2.

- `gbin a m`: the generalised binomial coefficient `binom(a + m − 1, m)` with
  a complex top argument, equal to mathlib's `Ring.multichoose a m`
  (`gbin_eq_multichoose`).
- `lamF f`: the function `Λ_f` of (14.1), defined for every `f` with
  `f(1) = 1` by `f·log = Λ_f ∗ f`. For multiplicative `f` it is supported on
  prime powers, and `Λ_f(p) = f(p) log p`.
- `tauF f`: the function `τ_f` of (14.3), `τ_f(p^m) = binom(f(p) + m − 1, m)`.
- `tauK k`: the `k`-fold divisor function, `tauK k = tauK (k − 1) ∗ 1`.
- `remF f`: the function `r_f` with `f = τ_f ∗ r_f`; it vanishes at primes.
- `exercise14_8_linear`: Exercise 14.8, with the constant linear in `M`.
- `theorem13_2_kappa_zero`: the case `κ = 0` of `theorem13_2_obligation`.

**Honesty frame.** Everything in this file is unconditional and elementary:
the algebra of multiplicative functions, and a mean-value theorem whose
hypothesis is that the prime sum is small. It proves nothing about the
distribution of primes by itself. `theorem13_2_obligation` stays open and
frozen: only its `κ = 0` half is proved here, as a separate theorem. Exercise
14.8 is a textbook exercise; writing it out is formalisation, not new
mathematics.
-/

namespace PsiQ2

open Finset ArithmeticFunction

noncomputable section

namespace MeanValueElementary

attribute [local instance 10] Classical.propDecidable

section Binomial

/-! ## The generalised binomial coefficient -/

/-- **The generalised binomial coefficient** `binom(a + m − 1, m)
= a(a + 1)⋯(a + m − 1)/m!`, the coefficient of `z^m` in `(1 − z)^{−a}`. -/
def gbin (a : ℂ) (m : ℕ) : ℂ := (∏ i ∈ range m, (a + i)) / (m.factorial : ℂ)

/-- The real counterpart, used for the bounds. -/
def gbinR (t : ℝ) (m : ℕ) : ℝ := (∏ i ∈ range m, (t + i)) / (m.factorial : ℝ)

theorem asc_eval_eq_prod (a : ℂ) (m : ℕ) :
    (ascPochhammer ℂ m).eval a = ∏ i ∈ range m, (a + i) := by
  induction m with
  | zero => simp
  | succ m ih => rw [ascPochhammer_succ_eval, ih, prod_range_succ]

/-- `gbin` is mathlib's generalised binomial coefficient `Ring.multichoose`. -/
theorem gbin_eq_multichoose (a : ℂ) (m : ℕ) : gbin a m = Ring.multichoose a m := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a m
  rw [Polynomial.ascPochhammer_smeval_eq_eval, asc_eval_eq_prod, nsmul_eq_mul] at h
  have hf : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  rw [gbin, ← h]
  field_simp

theorem gbinR_cast (t : ℝ) (m : ℕ) : ((gbinR t m : ℝ) : ℂ) = gbin (t : ℂ) m := by
  simp [gbinR, gbin]

theorem gbin_zero (a : ℂ) : gbin a 0 = 1 := by simp [gbin]

theorem gbin_one (a : ℂ) : gbin a 1 = a := by simp [gbin]

theorem gbinR_zero (t : ℝ) : gbinR t 0 = 1 := by simp [gbinR]

theorem gbinR_one (t : ℝ) : gbinR t 1 = t := by simp [gbinR]

theorem gbin_zero_left (m : ℕ) (hm : m ≠ 0) : gbin 0 m = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  simp [gbin, prod_range_succ']

/-- The first-order recursion `(m + 1)·binom(a + m, m + 1) = (a + m)·binom(a + m − 1, m)`. -/
theorem gbin_succ (a : ℂ) (m : ℕ) :
    ((m : ℂ) + 1) * gbin a (m + 1) = (a + m) * gbin a m := by
  have hf : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hm : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  simp only [gbin, prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp

/-- **The identity behind `Λ_{τ_f}`**: `m·binom(a + m − 1, m) = a Σ_{i<m} binom(a + i − 1, i)`. -/
theorem gbin_mul_sum (a : ℂ) (m : ℕ) :
    (m : ℂ) * gbin a m = a * ∑ i ∈ range m, gbin a i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, gbin_succ, sum_range_succ, mul_add, ← ih]
    ring

/-- **Vandermonde for `gbin`**: the coefficients of `(1 − z)^{−a}(1 − z)^{−b}`. -/
theorem gbin_add (a b : ℂ) (m : ℕ) :
    gbin (a + b) m = ∑ ij ∈ antidiagonal m, gbin a ij.1 * gbin b ij.2 := by
  simp only [gbin_eq_multichoose]
  have h := Ring.add_choose_eq (r := -a) (s := -b) m (Commute.all _ _)
  rw [← neg_add, Ring.choose_neg'] at h
  simp only [Ring.choose_neg'] at h
  have key : ∀ n : ℕ, ∀ z : ℂ, (Int.negOnePow n) • z = (-1 : ℂ) ^ n * z := by
    intro n z
    rw [Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast]
  simp only [key] at h
  have h2 : ∀ ij ∈ antidiagonal m, (-1 : ℂ) ^ ij.1 * Ring.multichoose a ij.1 *
      ((-1 : ℂ) ^ ij.2 * Ring.multichoose b ij.2) =
      (-1 : ℂ) ^ m * (Ring.multichoose a ij.1 * Ring.multichoose b ij.2) := by
    intro ij hij
    rw [HasAntidiagonal.mem_antidiagonal] at hij
    rw [← hij, pow_add]
    ring
  rw [sum_congr rfl h2, ← mul_sum] at h
  have hne : ((-1 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact mul_left_cancel₀ hne h

theorem gbinR_add (s t : ℝ) (m : ℕ) :
    gbinR (s + t) m = ∑ ij ∈ antidiagonal m, gbinR s ij.1 * gbinR t ij.2 := by
  have h := gbin_add (s : ℂ) (t : ℂ) m
  rw [← Complex.ofReal_add] at h
  simp only [← gbinR_cast, ← Complex.ofReal_mul, ← Complex.ofReal_sum] at h
  exact_mod_cast h

/-- `binom(m, m) = 1`: the coefficients of `(1 − z)^{−1}`. -/
theorem gbinR_one_left (m : ℕ) : gbinR 1 m = 1 := by
  have hf : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hp : ∏ i ∈ range m, ((1 : ℝ) + i) = (m.factorial : ℝ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [prod_range_succ, ih (by exact_mod_cast Nat.factorial_ne_zero m),
        Nat.factorial_succ, Nat.cast_mul]
      push_cast
      ring
  rw [gbinR, hp, div_self hf]

theorem gbinR_nonneg (t : ℝ) (ht : 0 ≤ t) (m : ℕ) : 0 ≤ gbinR t m :=
  div_nonneg (prod_nonneg fun i _ => by positivity) (by positivity)

theorem gbinR_mono (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (m : ℕ) : gbinR s m ≤ gbinR t m := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => by linarith)

/-- `‖binom(a + m − 1, m)‖ ≤ binom(‖a‖ + m − 1, m)`. -/
theorem norm_gbin_le (a : ℂ) (m : ℕ) : ‖gbin a m‖ ≤ gbinR ‖a‖ m := by
  rw [gbin, gbinR, norm_div, norm_prod, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => ?_)
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_natCast]

/-- The hockey-stick identity `binom(k + m, m) = Σ_{j ≤ m} binom(k + j − 1, j)`. -/
theorem gbinR_succ_left (t : ℝ) (m : ℕ) :
    gbinR (t + 1) m = ∑ j ∈ range (m + 1), gbinR t j := by
  rw [gbinR_add, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [gbinR_one_left]

end Binomial

section Construction

/-! ## Multiplicative functions from prime-power values -/

variable {R : Type*} [CommMonoidWithZero R]

/-- The multiplicative function whose value at `p^e` is `g p e`. -/
def ofPP (g : ℕ → ℕ → R) : ArithmeticFunction R :=
  ⟨fun n => if n = 0 then 0 else n.factorization.prod g, by simp⟩

theorem ofPP_apply (g : ℕ → ℕ → R) {n : ℕ} (hn : n ≠ 0) :
    ofPP g n = n.factorization.prod g := by
  simp [ofPP, hn]

theorem ofPP_isMultiplicative (g : ℕ → ℕ → R) :
    (ofPP g).IsMultiplicative := by
  refine ⟨by simp [ofPP], fun {m n} hmn => ?_⟩
  rcases Nat.eq_zero_or_pos m with (rfl | hm)
  · simp [ofPP]
  rcases Nat.eq_zero_or_pos n with (rfl | hn)
  · simp [ofPP]
  rw [ofPP_apply g (Nat.mul_ne_zero hm.ne' hn.ne'), ofPP_apply g hm.ne', ofPP_apply g hn.ne',
    Nat.factorization_mul_of_coprime hmn,
    Finsupp.prod_add_index_of_disjoint hmn.disjoint_primeFactors]

theorem ofPP_prime_pow (g : ℕ → ℕ → R) (hg : ∀ p, g p 0 = 1) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ofPP g (p ^ e) = g p e := by
  rw [ofPP_apply g (pow_ne_zero e hp.ne_zero), hp.factorization_pow,
    Finsupp.prod_single_index (hg p)]

/-- **Bounds pass to all `n` from the prime powers.** -/
theorem norm_le_of_prime_pow {f : ArithmeticFunction ℂ} {g : ArithmeticFunction ℝ}
    (hf : f.IsMultiplicative) (hg : g.IsMultiplicative)
    (hpp : ∀ p e, p.Prime → ‖f (p ^ e)‖ ≤ g (p ^ e)) (n : ℕ) : ‖f n‖ ≤ g n := by
  rcases Nat.eq_zero_or_pos n with (rfl | hn)
  · simp
  rw [hf.multiplicative_factorization f hn.ne', hg.multiplicative_factorization g hn.ne',
    Finsupp.prod, Finsupp.prod, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun p hp => hpp p _ (Nat.prime_of_mem_primeFactors hp))

/-- A convolution at a prime power, as a sum over the exponent. -/
theorem mul_apply_prime_pow {S : Type*} [CommSemiring S] (f g : ArithmeticFunction S) {p : ℕ}
    (hp : p.Prime) (e : ℕ) :
    (f * g) (p ^ e) = ∑ j ∈ range (e + 1), f (p ^ j) * g (p ^ (e - j)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => f a * g b),
    Nat.sum_divisors_prime_pow hp]
  refine sum_congr rfl fun j hj => ?_
  rw [Nat.pow_div (Nat.lt_succ_iff.mp (mem_range.mp hj)) hp.pos]

end Construction

section TauFunctions

/-! ## `τ_f`, `τ_k` and `r_f` -/

/-- **`τ_f`** (14.3): the multiplicative function with
`τ_f(p^m) = binom(f(p) + m − 1, m)`. -/
def tauF (f : ArithmeticFunction ℂ) : ArithmeticFunction ℂ := ofPP fun p e => gbin (f p) e

/-- **`τ_k`**, the `k`-fold divisor function: `τ_k(p^m) = binom(k + m − 1, m)`. -/
def tauK (k : ℕ) : ArithmeticFunction ℝ := ofPP fun _ e => gbinR k e

theorem tauF_isMultiplicative (f : ArithmeticFunction ℂ) : (tauF f).IsMultiplicative :=
  ofPP_isMultiplicative _

theorem tauK_isMultiplicative (k : ℕ) : (tauK k).IsMultiplicative :=
  ofPP_isMultiplicative _

theorem tauF_prime_pow (f : ArithmeticFunction ℂ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    tauF f (p ^ e) = gbin (f p) e :=
  ofPP_prime_pow _ (fun _ => gbin_zero _) hp e

theorem tauK_prime_pow (k : ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    tauK k (p ^ e) = gbinR k e :=
  ofPP_prime_pow _ (fun _ => gbinR_zero _) hp e

/-- `τ_f(p) = f(p)`. -/
theorem tauF_prime (f : ArithmeticFunction ℂ) {p : ℕ} (hp : p.Prime) : tauF f p = f p := by
  simpa [gbin_one] using tauF_prime_pow f hp 1

theorem tauK_prime (k : ℕ) {p : ℕ} (hp : p.Prime) : tauK k p = k := by
  simpa [gbinR_one] using tauK_prime_pow k hp 1

theorem tauK_nonneg (k : ℕ) (n : ℕ) : 0 ≤ tauK k n := by
  rcases Nat.eq_zero_or_pos n with (rfl | hn)
  · simp
  rw [(tauK_isMultiplicative k).multiplicative_factorization _ hn.ne', Finsupp.prod]
  refine prod_nonneg fun p hp => ?_
  rw [tauK_prime_pow k (Nat.prime_of_mem_primeFactors hp)]
  exact gbinR_nonneg _ (Nat.cast_nonneg _) _

/-- `τ_1 = 1` on the positive integers. -/
theorem tauK_one_apply {n : ℕ} (hn : n ≠ 0) : tauK 1 n = 1 := by
  rw [tauK, ofPP_apply _ hn]
  simp [Finsupp.prod, gbinR_one_left]

/-- **`τ_k` is the `k`-fold divisor function**: `τ_{k+1} = τ_k ∗ 1`. -/
theorem tauK_succ (k : ℕ) :
    tauK (k + 1) = tauK k * ((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) := by
  refine (IsMultiplicative.eq_iff_eq_on_prime_powers _ (tauK_isMultiplicative (k + 1)) _
    ((tauK_isMultiplicative k).mul isMultiplicative_zeta.natCast)).mpr fun p e hp => ?_
  rw [mul_apply_prime_pow _ _ hp, tauK_prime_pow _ hp, Nat.cast_succ, gbinR_succ_left]
  refine sum_congr rfl fun j _ => ?_
  rw [tauK_prime_pow _ hp, natCoe_apply, zeta_apply_ne (pow_ne_zero _ hp.ne_zero)]
  simp

/-- `τ_2` is the number of divisors. -/
theorem tauK_two_apply (n : ℕ) : tauK 2 n = (n.divisors.card : ℝ) := by
  rcases Nat.eq_zero_or_pos n with (rfl | hn)
  · simp
  rw [show (2 : ℕ) = 1 + 1 from rfl, tauK_succ, coe_mul_zeta_apply,
    Finset.card_eq_sum_ones, Nat.cast_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [tauK_one_apply (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)), Nat.cast_one]

/-- **`|τ_f| ≤ τ_k`** when `|f(p)| ≤ k` at every prime. -/
theorem norm_tauF_le (f : ArithmeticFunction ℂ) (k : ℕ) (hk : ∀ p, p.Prime → ‖f p‖ ≤ k)
    (n : ℕ) : ‖tauF f n‖ ≤ tauK k n := by
  refine norm_le_of_prime_pow (tauF_isMultiplicative f) (tauK_isMultiplicative k)
    (fun p e hp => ?_) n
  rw [tauF_prime_pow f hp, tauK_prime_pow k hp]
  exact (norm_gbin_le _ _).trans (gbinR_mono _ _ (norm_nonneg _) (hk p hp) _)

/-- `τ_f ∗ τ_{−f} = 1`: `τ_{−f}` is the Dirichlet inverse of `τ_f`. -/
theorem tauF_mul_tauF_neg (f : ArithmeticFunction ℂ) : tauF f * tauF (-f) = 1 := by
  refine (IsMultiplicative.eq_iff_eq_on_prime_powers _
    ((tauF_isMultiplicative f).mul (tauF_isMultiplicative (-f))) _ isMultiplicative_one).mpr fun p e hp => ?_
  rw [mul_apply_prime_pow _ _ hp]
  simp only [tauF_prime_pow _ hp, neg_apply]
  rw [← Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun ij => gbin (f p) ij.1 * gbin (-f p) ij.2),
    ← gbin_add, add_neg_cancel]
  rcases Nat.eq_zero_or_pos e with (rfl | he)
  · simp [gbin_zero]
  rw [gbin_zero_left e he.ne', ArithmeticFunction.one_apply_ne]
  exact fun h => (Nat.pow_eq_one.mp h).elim (fun h1 => hp.one_lt.ne' h1) (fun h0 => he.ne' h0)

/-- **`r_f`**, defined by `f = τ_f ∗ r_f`: `r_f = f ∗ τ_{−f}`. -/
def remF (f : ArithmeticFunction ℂ) : ArithmeticFunction ℂ := f * tauF (-f)

theorem tauF_mul_remF (f : ArithmeticFunction ℂ) : tauF f * remF f = f := by
  rw [remF, mul_left_comm, tauF_mul_tauF_neg, mul_one]

theorem remF_isMultiplicative {f : ArithmeticFunction ℂ} (hf : f.IsMultiplicative) :
    (remF f).IsMultiplicative :=
  hf.mul (tauF_isMultiplicative _)

/-- `r_f(p) = 0`: `r_f` is supported on squarefull integers. -/
theorem remF_prime {f : ArithmeticFunction ℂ} (hf : f.IsMultiplicative) {p : ℕ} (hp : p.Prime) :
    remF f p = 0 := by
  have h := mul_apply_prime_pow f (tauF (-f)) hp 1
  rw [pow_one] at h
  rw [remF, h]
  simp [sum_range_succ, tauF_prime_pow _ hp, gbin_zero, gbin_one, hf.map_one]

/-- **`|r_f(p^m)| ≤ τ_{2k}(p^m)`** when `|f| ≤ τ_k`. -/
theorem norm_remF_prime_pow_le {f : ArithmeticFunction ℂ} (k : ℕ)
    (hfk : ∀ n, ‖f n‖ ≤ tauK k n) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ‖remF f (p ^ e)‖ ≤ tauK (2 * k) (p ^ e) := by
  rw [remF, mul_apply_prime_pow _ _ hp, tauK_prime_pow _ hp, two_mul, Nat.cast_add,
    gbinR_add, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  have hfp : ‖f p‖ ≤ k := by simpa [tauK_prime k hp] using hfk p
  refine mul_le_mul ?_ ?_ (norm_nonneg _) (gbinR_nonneg _ (Nat.cast_nonneg _) _)
  · simpa [tauK_prime_pow k hp] using hfk (p ^ j)
  · rw [tauF_prime_pow _ hp, neg_apply]
    exact (norm_gbin_le _ _).trans (gbinR_mono _ _ (norm_nonneg _) (by rwa [norm_neg]) _)

end TauFunctions

section LambdaF

/-! ## `Λ_f` and the identity `f·log = Λ_f ∗ f` (14.1) -/

/-- The recursion behind `Λ_f`: `Λ_f(n) = f(n) log n − Σ_{d | n, d < n} Λ_f(d) f(n/d)`,
which is (14.1) solved for its top term when `f(1) = 1`. -/
def lamAux (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  f n * (Real.log n : ℂ) - ∑ d ∈ n.properDivisors.attach,
    have := (Nat.mem_properDivisors.mp d.2).2
    lamAux f d.1 * f (n / d.1)
termination_by n

theorem lamAux_eq (f : ℕ → ℂ) (n : ℕ) :
    lamAux f n = f n * (Real.log n : ℂ) - ∑ d ∈ n.properDivisors, lamAux f d * f (n / d) := by
  rw [lamAux]
  exact congrArg _ (sum_attach n.properDivisors (fun d => lamAux f d * f (n / d)))

/-- **`Λ_f`**, the arithmetic function with `f·log = Λ_f ∗ f` (14.1). -/
def lamF (f : ArithmeticFunction ℂ) : ArithmeticFunction ℂ :=
  ⟨lamAux f, by rw [lamAux_eq]; simp⟩

theorem lamF_apply (f : ArithmeticFunction ℂ) (n : ℕ) : lamF f n = lamAux f n := rfl

theorem lamF_one (f : ArithmeticFunction ℂ) : lamF f 1 = 0 := by
  rw [lamF_apply, lamAux_eq]
  simp

/-- **(14.1)**: `Σ_{d | n} Λ_f(d) f(n/d) = f(n) log n` whenever `f(1) = 1`. -/
theorem sum_divisors_lamF (f : ArithmeticFunction ℂ) (hf1 : f 1 = 1) (n : ℕ) :
    ∑ d ∈ n.divisors, lamF f d * f (n / d) = f n * (Real.log n : ℂ) := by
  rcases Nat.eq_zero_or_pos n with (rfl | hn)
  · simp
  rw [← Nat.insert_self_properDivisors hn.ne', sum_insert Nat.self_notMem_properDivisors,
    Nat.div_self hn, hf1, mul_one, lamF_apply, lamAux_eq]
  simp only [lamF_apply]
  ring

/-- (14.1) as an identity of arithmetic functions. -/
theorem lamF_mul (f : ArithmeticFunction ℂ) (hf1 : f 1 = 1) (n : ℕ) :
    (lamF f * f) n = f n * (Real.log n : ℂ) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => lamF f a * f b)]
  exact sum_divisors_lamF f hf1 n

/-- **Uniqueness**: any `g` with `Σ_{d | n} g(d) f(n/d) = f(n) log n` is `Λ_f`. -/
theorem eq_lamF_of_sum (f : ArithmeticFunction ℂ) (hf1 : f 1 = 1) (g : ℕ → ℂ)
    (hg : ∀ n, 0 < n → ∑ d ∈ n.divisors, g d * f (n / d) = f n * (Real.log n : ℂ)) :
    ∀ n, 0 < n → g n = lamF f n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have h1 := hg n hn
    have h2 := sum_divisors_lamF f hf1 n
    rw [← Nat.insert_self_properDivisors hn.ne', sum_insert Nat.self_notMem_properDivisors,
      Nat.div_self hn, hf1, mul_one] at h1 h2
    have hsum : ∑ d ∈ n.properDivisors, g d * f (n / d) =
        ∑ d ∈ n.properDivisors, lamF f d * f (n / d) := by
      refine sum_congr rfl fun d hd => ?_
      have hd' := Nat.mem_properDivisors.mp hd
      rw [ih d hd'.2 (Nat.pos_of_dvd_of_pos hd'.1 hn)]
    rw [hsum] at h1
    linear_combination h1 - h2

/-- **The derivation property at coprime arguments**: for `g` supported on prime
powers and multiplicative `f`, the convolution splits as `T(a)f(b) + f(a)T(b)`. -/
theorem sum_divisors_pp_mul (f : ArithmeticFunction ℂ) (hf : f.IsMultiplicative) (g : ℕ → ℂ)
    {a b : ℕ} (hab : a.Coprime b) :
    ∑ d ∈ (a * b).divisors.filter IsPrimePow, g d * f (a * b / d) =
      (∑ d ∈ a.divisors.filter IsPrimePow, g d * f (a / d)) * f b +
        f a * ∑ d ∈ b.divisors.filter IsPrimePow, g d * f (b / d) := by
  rw [Nat.mul_divisors_filter_prime_pow hab, filter_union,
    sum_union (Nat.disjoint_divisors_filter_isPrimePow hab), sum_mul, mul_sum]
  congr 1
  · refine sum_congr rfl fun d hd => ?_
    have hda : d ∣ a := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
    have hd0 : 0 < d := (mem_filter.mp hd).2.pos
    obtain ⟨c, rfl⟩ := hda
    rw [mul_assoc, Nat.mul_div_cancel_left _ hd0, Nat.mul_div_cancel_left _ hd0,
      hf.map_mul_of_coprime (Nat.Coprime.coprime_mul_left hab), mul_assoc]
  · refine sum_congr rfl fun d hd => ?_
    have hdb : d ∣ b := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
    rw [Nat.mul_div_assoc a hdb, hf.map_mul_of_coprime
      (Nat.Coprime.coprime_div_right hab hdb)]
    ring

/-- **(14.1) from the prime powers.** If `g` is supported on prime powers and
satisfies (14.1) at every prime power, it satisfies (14.1) everywhere. -/
theorem sum_divisors_of_prime_pow (f : ArithmeticFunction ℂ) (hf : f.IsMultiplicative)
    (g : ℕ → ℂ) (hg0 : ∀ n, ¬ IsPrimePow n → g n = 0)
    (hpp : ∀ p e, p.Prime →
      ∑ d ∈ (p ^ e).divisors, g d * f (p ^ e / d) = f (p ^ e) * (Real.log (p ^ e : ℕ) : ℂ)) :
    ∀ n, ∑ d ∈ n.divisors, g d * f (n / d) = f n * (Real.log n : ℂ) := by
  have hfilt : ∀ n, ∑ d ∈ n.divisors, g d * f (n / d) =
      ∑ d ∈ n.divisors.filter IsPrimePow, g d * f (n / d) := by
    intro n
    rw [sum_filter]
    refine sum_congr rfl fun d _ => ?_
    split_ifs with h
    · rfl
    · rw [hg0 d h, zero_mul]
  intro n
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p e hp => exact hpp p e hp
  | coprime a b ha hb hab iha ihb =>
    rw [hfilt] at iha ihb ⊢
    rw [sum_divisors_pp_mul f hf g hab, iha, ihb, hf.map_mul_of_coprime hab, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast (by omega : a ≠ 0)) (by exact_mod_cast (by omega : b ≠ 0))]
    push_cast
    ring

/-- **`Λ_f` is supported on prime powers**, for multiplicative `f`. -/
theorem lamF_eq_zero_of_not_isPrimePow (f : ArithmeticFunction ℂ) (hf : f.IsMultiplicative)
    {n : ℕ} (hn : ¬ IsPrimePow n) : lamF f n = 0 := by
  rcases Nat.eq_zero_or_pos n with (rfl | hn0)
  · simp
  set g : ℕ → ℂ := fun m => if IsPrimePow m then lamF f m else 0 with hgdef
  have hpp : ∀ p e, p.Prime → ∑ d ∈ (p ^ e).divisors, g d * f (p ^ e / d) =
      f (p ^ e) * (Real.log (p ^ e : ℕ) : ℂ) := by
    intro p e hp
    rw [← sum_divisors_lamF f hf.map_one]
    refine sum_congr rfl fun d hd => ?_
    obtain ⟨j, -, rfl⟩ := (Nat.mem_divisors_prime_pow hp e).mp hd
    rcases Nat.eq_zero_or_pos j with (rfl | hj)
    · simp [hgdef, lamF_one, not_isPrimePow_one]
    · simp [hgdef, (hp.isPrimePow.pow hj.ne')]
  have hall := sum_divisors_of_prime_pow f hf g (fun m hm => by simp [hgdef, hm]) hpp
  have := eq_lamF_of_sum f hf.map_one g (fun m _ => hall m) n hn0
  rw [← this]
  simp [hgdef, hn]

/-- **`Λ_f(p) = f(p) log p`.** -/
theorem lamF_prime (f : ArithmeticFunction ℂ) {p : ℕ}
    (hp : p.Prime) : lamF f p = f p * (Real.log p : ℂ) := by
  rw [lamF_apply, lamAux_eq, hp.properDivisors]
  simp [← lamF_apply, lamF_one]

/-- The explicit `Λ_{τ_f}`: `f(p) log p` at every power `p^m`, `m ≥ 1`. -/
def lamTau (f : ArithmeticFunction ℂ) (n : ℕ) : ℂ :=
  f n.minFac * (Λ n : ℂ)

theorem lamTau_prime_pow (f : ArithmeticFunction ℂ) {p : ℕ} (hp : p.Prime) {e : ℕ} (he : e ≠ 0) :
    lamTau f (p ^ e) = f p * (Real.log p : ℂ) := by
  rw [lamTau, Nat.Prime.pow_minFac hp he, vonMangoldt_apply_pow he, vonMangoldt_apply_prime hp]

/-- **(14.1) for `τ_f`**, with the explicit `Λ_{τ_f}`. -/
theorem sum_divisors_lamTau (f : ArithmeticFunction ℂ) (n : ℕ) :
    ∑ d ∈ n.divisors, lamTau f d * tauF f (n / d) = tauF f n * (Real.log n : ℂ) := by
  refine sum_divisors_of_prime_pow (tauF f) (tauF_isMultiplicative f) (lamTau f)
    (fun m hm => by simp [lamTau, vonMangoldt_eq_zero_iff.mpr hm]) (fun p e hp => ?_) n
  rw [Nat.sum_divisors_prime_pow hp, sum_range_succ', pow_zero]
  simp only [lamTau, Nat.minFac_one, vonMangoldt_apply_one, Complex.ofReal_zero, mul_zero,
    zero_mul, add_zero]
  have hterm : ∀ j ∈ range e, f (p ^ (j + 1)).minFac * (Λ (p ^ (j + 1)) : ℂ) *
      tauF f (p ^ e / p ^ (j + 1)) = f p * (Real.log p : ℂ) * gbin (f p) (e - 1 - j) := by
    intro j hj
    have hje : j + 1 ≤ e := mem_range.mp hj
    rw [← lamTau, lamTau_prime_pow f hp (Nat.succ_ne_zero j), Nat.pow_div hje hp.pos,
      tauF_prime_pow f hp]
    congr 2
    omega
  rw [sum_congr rfl hterm, ← mul_sum, tauF_prime_pow f hp, Nat.cast_pow, Real.log_pow]
  rcases Nat.eq_zero_or_pos e with (rfl | he)
  · simp
  have hrefl : ∑ j ∈ range e, gbin (f p) (e - 1 - j) = ∑ i ∈ range e, gbin (f p) i := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    congr 1
    have := mem_range.mp hj
    omega
  rw [hrefl]
  have key := gbin_mul_sum (f p) e
  rw [Complex.ofReal_mul, Complex.ofReal_natCast]
  linear_combination (-(Real.log p : ℂ)) * key

/-- **`Λ_{τ_f}(p^m) = f(p) log p`** for every `m ≥ 1`. -/
theorem lamF_tauF_eq (f : ArithmeticFunction ℂ) {n : ℕ} (hn : 0 < n) :
    lamF (tauF f) n = lamTau f n :=
  (eq_lamF_of_sum (tauF f) (tauF_isMultiplicative f).map_one (lamTau f)
    (fun m _ => sum_divisors_lamTau f m) n hn).symm

/-- **`|Λ_{τ_f}| ≤ kΛ`** when `|f(p)| ≤ k`. -/
theorem norm_lamTau_le (f : ArithmeticFunction ℂ) (k : ℕ) (hk : ∀ p, p.Prime → ‖f p‖ ≤ k)
    (n : ℕ) : ‖lamTau f n‖ ≤ k * Λ n := by
  rw [lamTau, norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
  by_cases h : IsPrimePow n
  · exact mul_le_mul_of_nonneg_right (hk _ (Nat.minFac_prime h.ne_one)) vonMangoldt_nonneg
  · simp [vonMangoldt_eq_zero_iff.mpr h]

end LambdaF

section Sums

/-! ## Summation identities -/

theorem Ioc_zero_eq_Icc (N : ℕ) : Ioc 0 N = Icc 1 N := by
  ext n
  simp only [mem_Ioc, mem_Icc]
  omega

/-- The partial sum `S(n) = Σ_{m ≤ n} F(m)`. -/
def psum (F : ℕ → ℂ) (n : ℕ) : ℂ := ∑ m ∈ Ioc 0 n, F m

theorem psum_zero (F : ℕ → ℂ) : psum F 0 = 0 := by simp [psum]

theorem psum_one (F : ℕ → ℂ) : psum F 1 = F 1 := by simp [psum]

/-- **The hyperbola swap**: `Σ_{Y < a ≤ N} Σ_{b ≤ N/a} = Σ_{b ≤ N} Σ_{Y < a ≤ N/b}`. -/
theorem sum_Ioc_swap (N Y : ℕ) (w : ℕ → ℕ → ℂ) :
    ∑ a ∈ Ioc Y N, ∑ b ∈ Ioc 0 (N / a), w a b =
      ∑ b ∈ Ioc 0 N, ∑ a ∈ Ioc Y (N / b), w a b := by
  refine sum_comm' fun a b => ?_
  simp only [mem_Ioc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    have ha : 0 < a := by omega
    have hba : b * a ≤ N := (Nat.le_div_iff_mul_le ha).mp h4
    refine ⟨⟨h1, (Nat.le_div_iff_mul_le h3).mpr (by rw [mul_comm]; exact hba)⟩, h3, ?_⟩
    exact le_trans (Nat.le_mul_of_pos_right b ha) hba
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    have hab : a * b ≤ N := (Nat.le_div_iff_mul_le h3).mp h2
    have ha : 0 < a := by omega
    refine ⟨⟨h1, le_trans (Nat.le_mul_of_pos_right a h3) hab⟩, h3, ?_⟩
    exact (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; exact hab)

/-- **(14.2)**: `Σ_{n ≤ N} f(n) log n = Σ_{a ≤ N} Λ_f(a) Σ_{b ≤ N/a} f(b)`. -/
theorem sum_mul_log_eq (f : ArithmeticFunction ℂ) (hf1 : f 1 = 1) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, f n * (Real.log n : ℂ) = ∑ a ∈ Ioc 0 N, lamF f a * psum f (N / a) := by
  simp only [psum]
  rw [← sum_Ioc_mul_eq_sum_sum]
  exact sum_congr rfl fun n _ => (lamF_mul f hf1 n).symm

/-- **(14.2), split at `a ≤ Y`**: the large `a` are regrouped by `b`. -/
theorem sum_mul_log_split (f : ArithmeticFunction ℂ) (hf1 : f 1 = 1) (N Y : ℕ) (hY : Y ≤ N) :
    ∑ n ∈ Ioc 0 N, f n * (Real.log n : ℂ) =
      ∑ a ∈ Ioc 0 Y, lamF f a * psum f (N / a) +
        ∑ b ∈ Ioc 0 N, f b * ∑ a ∈ Ioc Y (N / b), lamF f a := by
  rw [sum_mul_log_eq f hf1, ← sum_Ioc_consecutive _ (Nat.zero_le Y) hY]
  congr 1
  simp only [psum, mul_sum]
  rw [sum_Ioc_swap N Y (fun a b => lamF f a * f b)]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => by ring

/-- **The log weight by summation by parts**:
`Σ_{n ≤ N} F(n)(w(N) − w(n)) = Σ_{1 ≤ m < N} S(m)(w(m+1) − w(m))`. -/
theorem sum_mul_sub_eq (F : ℕ → ℂ) (w : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, F n * ((w N : ℂ) - w n) =
      ∑ m ∈ Ico 1 N, psum F m * ((w (m + 1) : ℂ) - w m) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with (rfl | hN)
    · simp
    rw [sum_Ioc_succ_top (Nat.zero_le N), sum_Ico_succ_top hN, ← ih, sub_self, mul_zero,
      add_zero, psum, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun n _ => by ring

end Sums

section Estimates

/-! ## Elementary estimates -/

theorem log_natDiv_le (N a : ℕ) : Real.log ((N / a : ℕ) : ℝ) ≤ Real.log N := by
  rcases Nat.eq_zero_or_pos (N / a) with (h | h)
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg N
  · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast Nat.div_le_self N a)

theorem sum_inv_Ioc_le (N : ℕ) : ∑ m ∈ Ioc 0 N, (1 : ℝ) / m ≤ 1 + Real.log N := by
  rw [Ioc_zero_eq_Icc]
  exact sum_inv_le_one_add_log N

/-- `Σ_{n ≤ N} τ_k(n)/n ≤ (1 + log N)^k` for `k ≥ 1`. -/
theorem sum_tauK_div_le (k : ℕ) (hk : 1 ≤ k) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, tauK k n / n ≤ (1 + Real.log N) ^ k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [pow_one]
    refine le_trans (le_of_eq (sum_congr rfl fun n hn => ?_)) (sum_inv_Ioc_le N)
    rw [tauK_one_apply (by have := (mem_Ioc.mp hn).1; omega)]
  | succ k hk ih =>
    set u : ArithmeticFunction ℝ := ⟨fun n => tauK k n / n, by simp⟩ with hu
    set v : ArithmeticFunction ℝ := ⟨fun n => 1 / n, by simp⟩ with hv
    have hconv : ∀ n, (u * v) n = tauK (k + 1) n / n := by
      intro n
      rw [tauK_succ, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, sum_div]
      refine sum_congr rfl fun x hx => ?_
      obtain ⟨hx1, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hx
      have h1 : x.1 ≠ 0 := left_ne_zero_of_mul (hx1 ▸ hn)
      have h2 : x.2 ≠ 0 := right_ne_zero_of_mul (hx1 ▸ hn)
      rw [natCoe_apply, zeta_apply_ne h2, ← hx1]
      simp only [hu, hv, ArithmeticFunction.coe_mk, Nat.cast_mul, Nat.cast_one]
      field_simp
    have hsum := sum_Ioc_mul_eq_sum_sum u v N
    simp only [hconv] at hsum
    rw [hsum, pow_succ]
    calc ∑ n ∈ Ioc 0 N, u n * ∑ m ∈ Ioc 0 (N / n), v m
        ≤ ∑ n ∈ Ioc 0 N, u n * (1 + Real.log N) := by
          refine sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_ ?_
          · exact (sum_inv_Ioc_le (N / n)).trans (by linarith [log_natDiv_le N n])
          · exact div_nonneg (tauK_nonneg k n) (Nat.cast_nonneg n)
      _ = (∑ n ∈ Ioc 0 N, tauK k n / n) * (1 + Real.log N) := by rw [sum_mul]; rfl
      _ ≤ (1 + Real.log N) ^ k * (1 + Real.log N) :=
          mul_le_mul_of_nonneg_right ih (by linarith [Real.log_natCast_nonneg N])

/-- **The trivial bound** `Σ_{n ≤ N} τ_k(n) ≤ N(1 + log N)^{k−1}` for `k ≥ 1`. -/
theorem sum_tauK_le (k : ℕ) (hk : 1 ≤ k) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, tauK k n ≤ N * (1 + Real.log N) ^ (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rcases Nat.eq_zero_or_pos j with (rfl | hj)
  · simp only [add_zero, Nat.sub_self, pow_zero, mul_one]
    rw [sum_congr rfl fun n hn => tauK_one_apply (by have := (mem_Ioc.mp hn).1; omega)]
    simp
  rw [show 1 + j - 1 = j by omega, add_comm, tauK_succ, sum_Ioc_mul_zeta_eq_sum]
  calc ∑ n ∈ Ioc 0 N, tauK j n * ((N / n : ℕ) : ℝ)
      ≤ ∑ n ∈ Ioc 0 N, tauK j n * ((N : ℝ) / n) :=
        sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (Nat.cast_div_le) (tauK_nonneg j n)
    _ = N * ∑ n ∈ Ioc 0 N, tauK j n / n := by
        rw [mul_sum]
        exact sum_congr rfl fun n _ => by ring
    _ ≤ N * (1 + Real.log N) ^ j :=
        mul_le_mul_of_nonneg_left (sum_tauK_div_le j hj N) (Nat.cast_nonneg N)

/-- **Mertens' estimate, elementary form**: `Σ_{a ≤ N} Λ(a)/a ≤ log N + log 4 + 4`. -/
theorem sum_vonMangoldt_div_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ a ∈ Ioc 0 N, Λ a / a ≤ Real.log N + (Real.log 4 + 4) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hswap := PsiQ2.sum_log_eq_sum_vonMangoldt_mul_div N
  have hlog : ∑ k ∈ Icc 1 N, Real.log k ≤ N * Real.log N := by
    have := sum_le_card_nsmul (Icc 1 N) (fun k => Real.log k) (Real.log N) (fun k hk =>
      Real.log_le_log (by exact_mod_cast (mem_Icc.mp hk).1) (by exact_mod_cast (mem_Icc.mp hk).2))
    rwa [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at this
  have hpsi : ∑ d ∈ Icc 1 N, Λ d ≤ (Real.log 4 + 4) * N := by
    have := PsiQ2.TypeI.sum_mangoldt_le_chebyshev (N : ℝ) (Nat.cast_nonneg N)
    rwa [Nat.floor_natCast] at this
  have hlow : ∀ d ∈ Icc 1 N, Λ d * ((N : ℝ) / d - 1) ≤ Λ d * ((N / d : ℕ) : ℝ) := by
    intro d hd
    have hd0 : 0 < d := (mem_Icc.mp hd).1
    refine mul_le_mul_of_nonneg_left ?_ vonMangoldt_nonneg
    have h := Nat.lt_div_mul_add (a := N) hd0
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
    rw [sub_le_iff_le_add, div_le_iff₀ hd']
    have : (N : ℝ) < ((N / d : ℕ) : ℝ) * d + d := by exact_mod_cast h
    linarith
  have key : (N : ℝ) * ∑ d ∈ Icc 1 N, Λ d / d - ∑ d ∈ Icc 1 N, Λ d ≤ N * Real.log N := by
    have h1 := sum_le_sum hlow
    rw [← hswap] at h1
    have h2 : ∑ d ∈ Icc 1 N, Λ d * ((N : ℝ) / d - 1) =
        (N : ℝ) * ∑ d ∈ Icc 1 N, Λ d / d - ∑ d ∈ Icc 1 N, Λ d := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun d _ => by ring
    linarith
  rw [Ioc_zero_eq_Icc]
  have : (N : ℝ) * ∑ d ∈ Icc 1 N, Λ d / d ≤ N * (Real.log N + (Real.log 4 + 4)) := by
    nlinarith
  exact le_of_mul_le_mul_left this hN0

/-- **Powers of `log` against powers**: `(log x)^B ≤ (B/δ)^B x^δ` for `x ≥ 1`. -/
theorem log_rpow_le (x B δ : ℝ) (hx : 1 ≤ x) (hB : 0 < B) (hδ : 0 < δ) :
    Real.log x ^ B ≤ (B / δ) ^ B * x ^ δ := by
  have h := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ x) (div_pos hδ hB)
  have h0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have hx0 : 0 ≤ x := by linarith
  calc Real.log x ^ B ≤ (x ^ (δ / B) / (δ / B)) ^ B := Real.rpow_le_rpow h0 h hB.le
    _ = (B / δ) ^ B * x ^ δ := by
        rw [div_eq_mul_inv, Real.mul_rpow (Real.rpow_nonneg hx0 _) (by positivity),
          ← Real.rpow_mul hx0, div_mul_cancel₀ δ hB.ne', inv_div, mul_comm]

end Estimates

section Remainder

/-! ## The size of `r_f` -/

theorem gbinR_zero_left (m : ℕ) (hm : m ≠ 0) : gbinR 0 m = 0 := by
  have h := gbin_zero_left m hm
  rw [← Complex.ofReal_zero, ← gbinR_cast] at h
  exact_mod_cast h

/-- `binom(K + m − 1, m) ≤ (m + 1)^K`. -/
theorem gbinR_le_pow (K m : ℕ) : gbinR K m ≤ ((m : ℝ) + 1) ^ K := by
  induction K generalizing m with
  | zero =>
    rcases Nat.eq_zero_or_pos m with (rfl | hm)
    · simp [gbinR_zero]
    · simp [gbinR_zero_left m hm.ne']
  | succ K ih =>
    rw [Nat.cast_succ, gbinR_succ_left, pow_succ]
    calc ∑ j ∈ range (m + 1), gbinR K j ≤ ∑ _j ∈ range (m + 1), ((m : ℝ) + 1) ^ K := by
          refine sum_le_sum fun j hj => (ih j).trans ?_
          have : (j : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hj)
          exact pow_le_pow_left₀ (by positivity) (by linarith) K
      _ = ((m : ℝ) + 1) ^ K * ((m : ℝ) + 1) := by
          rw [sum_const, card_range, nsmul_eq_mul]
          push_cast
          ring

theorem summable_pow_mul_geom (K : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Summable fun m : ℕ => ((m : ℝ) + 1) ^ K * z ^ m := by
  have h := summable_pow_mul_geometric_of_norm_lt_one K
    (by rwa [Real.norm_of_nonneg hz0] : ‖z‖ < 1)
  have h1 := (summable_nat_add_iff 1).mpr h
  have hz : 0 < z ∨ z = 0 := hz0.lt_or_eq.imp id Eq.symm
  rcases hz with (hz | rfl)
  · refine (h1.div_const z).congr fun m => ?_
    push_cast
    rw [pow_succ]
    field_simp
  · refine summable_of_ne_finset_zero (s := {0}) fun m hm => ?_
    rw [mem_singleton] at hm
    simp [zero_pow hm]

/-- The weight `h(n) = |r_f(n)| n^{−3/4}`. -/
def remWeight (f : ArithmeticFunction ℂ) (n : ℕ) : ℝ :=
  ‖remF f n‖ * (n : ℝ) ^ (-(3 / 4 : ℝ))

theorem remWeight_nonneg (f : ArithmeticFunction ℂ) (n : ℕ) : 0 ≤ remWeight f n :=
  mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)

/-- **The weighted sum of `r_f` is bounded uniformly**: `Σ_{n ≤ N} |r_f(n)| n^{−3/4} ≤ W`,
with `W` depending only on `k`, for every multiplicative `f` with `|f| ≤ τ_k`. -/
theorem remWeight_sum_le (k : ℕ) : ∃ W : ℝ, 0 ≤ W ∧ ∀ f : ArithmeticFunction ℂ,
    f.IsMultiplicative → (∀ n, ‖f n‖ ≤ tauK k n) →
      ∀ N : ℕ, ∑ n ∈ Ioc 0 N, remWeight f n ≤ W := by
  set z₀ : ℝ := (2 : ℝ) ^ (-(3 / 4 : ℝ)) with hz₀
  have hz₀pos : 0 < z₀ := Real.rpow_pos_of_pos (by norm_num) _
  have hz₀1 : z₀ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  set c : ℕ → ℝ := fun m => ((m : ℝ) + 1) ^ (2 * k) * z₀ ^ m / z₀ ^ 2 with hc
  have hcs : Summable c := (summable_pow_mul_geom (2 * k) hz₀pos.le hz₀1).div_const _
  have hc0 : ∀ m, 0 ≤ c m := fun m => by positivity
  set C : ℝ := ∑' m, c m with hC
  have hC0 : 0 ≤ C := tsum_nonneg hc0
  have hZs : Summable fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)
    refine this.congr fun n => ?_
    rw [Real.rpow_neg (Nat.cast_nonneg n)]
  set Z : ℝ := ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ)) with hZ
  refine ⟨Real.exp (C * Z), (Real.exp_pos _).le, fun f hf hfk N => ?_⟩
  have hrem := remF_isMultiplicative hf
  -- the weight is multiplicative
  have h1 : remWeight f 1 = 1 := by simp [remWeight, hrem.map_one]
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n → remWeight f (m * n) = remWeight f m * remWeight f n := by
    intro m n hmn
    simp only [remWeight, hrem.map_mul_of_coprime hmn, norm_mul, Nat.cast_mul]
    rw [Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
    ring
  -- prime powers
  have hpp : ∀ p, p.Prime → ∀ m, remWeight f (p ^ m) ≤
      (if m = 0 then 1 else 0) + ((p : ℝ) ^ (-(3 / 2 : ℝ))) * c m := by
    intro p hp m
    set z : ℝ := (p : ℝ) ^ (-(3 / 4 : ℝ)) with hz
    have hz0 : 0 ≤ z := Real.rpow_nonneg (Nat.cast_nonneg p) _
    have hzz : z ≤ z₀ := Real.rpow_le_rpow_of_nonpos (by norm_num)
      (by exact_mod_cast hp.two_le) (by norm_num)
    have hz2 : (p : ℝ) ^ (-(3 / 2 : ℝ)) = z ^ 2 := by
      rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
      norm_num
    have hpow : ((p ^ m : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) = z ^ m := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm,
        Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
    rw [hz2]
    rcases Nat.lt_or_ge m 2 with (hm | hm)
    · interval_cases m
      · simp [h1]
        positivity
      · simp only [pow_one, one_ne_zero, ↓reduceIte, zero_add, remWeight, remF_prime hf hp,
          norm_zero, zero_mul]
        exact mul_nonneg (sq_nonneg _) (hc0 1)
    · have hm0 : m ≠ 0 := by omega
      simp only [hm0, ↓reduceIte, zero_add]
      rw [remWeight, hpow]
      have hb : ‖remF f (p ^ m)‖ ≤ ((m : ℝ) + 1) ^ (2 * k) := by
        refine (norm_remF_prime_pow_le k hfk hp m).trans ?_
        rw [tauK_prime_pow _ hp]
        exact_mod_cast gbinR_le_pow (2 * k) m
      have hzm : z ^ m ≤ z ^ 2 * (z₀ ^ m / z₀ ^ 2) := by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
        rw [pow_add, pow_add, mul_div_cancel_left₀ _ (pow_ne_zero 2 hz₀pos.ne')]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz0 hzz j) (sq_nonneg _)
      calc ‖remF f (p ^ m)‖ * z ^ m ≤ ((m : ℝ) + 1) ^ (2 * k) * (z ^ 2 * (z₀ ^ m / z₀ ^ 2)) :=
            mul_le_mul hb hzm (pow_nonneg hz0 m) (by positivity)
        _ = z ^ 2 * c m := by rw [hc]; ring
  have hδs : Summable fun m : ℕ => if m = 0 then (1 : ℝ) else 0 :=
    summable_of_ne_finset_zero (s := {0}) (fun m hm => by rw [mem_singleton] at hm; simp [hm])
  have hsumpp : ∀ {p : ℕ}, p.Prime → Summable fun m : ℕ => ‖remWeight f (p ^ m)‖ := by
    intro p hp
    refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_)
      (hδs.add (hcs.mul_left ((p : ℝ) ^ (-(3 / 2 : ℝ)))))
    rw [Real.norm_of_nonneg (remWeight_nonneg f _)]
    exact hpp p hp m
  have htsum : ∀ p, p.Prime → ∑' m, remWeight f (p ^ m) ≤
      Real.exp (C * (p : ℝ) ^ (-(3 / 2 : ℝ))) := by
    intro p hp
    have hs := hsumpp hp
    simp only [Real.norm_of_nonneg (remWeight_nonneg f _)] at hs
    refine (hs.tsum_le_tsum (hpp p hp)
      (hδs.add (hcs.mul_left ((p : ℝ) ^ (-(3 / 2 : ℝ)))))).trans ?_
    rw [hδs.tsum_add (hcs.mul_left _),
      tsum_ite_eq, tsum_mul_left, ← hC]
    have := Real.add_one_le_exp (C * (p : ℝ) ^ (-(3 / 2 : ℝ)))
    linarith [mul_comm C ((p : ℝ) ^ (-(3 / 2 : ℝ)))]
  obtain ⟨-, hHas⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    h1 hmul hsumpp (N + 1)
  have hsub : ∀ n ∈ Ioc 0 N, n ∈ (N + 1).smoothNumbers := fun n hn =>
    Nat.mem_smoothNumbers_of_lt (mem_Ioc.mp hn).1 (Nat.lt_succ_of_le (mem_Ioc.mp hn).2)
  have hfin : ∑ n ∈ Ioc 0 N, remWeight f n =
      ∑ n ∈ (Ioc 0 N).subtype (· ∈ (N + 1).smoothNumbers), remWeight f n := by
    rw [sum_subtype_eq_sum_filter, filter_true_of_mem hsub]
  rw [hfin]
  refine (sum_le_hasSum (f := fun m : (N + 1).smoothNumbers => remWeight f m) _
    (fun i _ => remWeight_nonneg f i) hHas).trans ?_
  calc ∏ p ∈ (N + 1).primesBelow, ∑' m, remWeight f (p ^ m)
      ≤ ∏ p ∈ (N + 1).primesBelow, Real.exp (C * (p : ℝ) ^ (-(3 / 2 : ℝ))) :=
        prod_le_prod₀ (fun p _ => tsum_nonneg fun m => remWeight_nonneg f _)
          (fun p hp => htsum p (Nat.prime_of_mem_primesBelow hp))
    _ = Real.exp (C * ∑ p ∈ (N + 1).primesBelow, (p : ℝ) ^ (-(3 / 2 : ℝ))) := by
        rw [← Real.exp_sum, mul_sum]
    _ ≤ Real.exp (C * Z) := by
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hC0)
        exact hZs.sum_le_tsum _ (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)

/-- **Consequences of the weighted bound.** -/
theorem rem_sum_div_le (f : ArithmeticFunction ℂ) (W : ℝ)
    (hW : ∀ N, ∑ n ∈ Ioc 0 N, remWeight f n ≤ W) (R N : ℕ) (hR : 1 ≤ R) :
    ∑ n ∈ Ioc R N, ‖remF f n‖ / n ≤ W * (R : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hterm : ∀ n ∈ Ioc R N, ‖remF f n‖ / n ≤ remWeight f n * (R : ℝ) ^ (-(1 / 4 : ℝ)) := by
    intro n hn
    have hRn : R < n := (mem_Ioc.mp hn).1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [remWeight, mul_assoc]
    have hsplit : (n : ℝ)⁻¹ = (n : ℝ) ^ (-(3 / 4 : ℝ)) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_add hn0, ← Real.rpow_neg_one]
      norm_num
    rw [div_eq_mul_inv, hsplit]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hn0.le _))
      (norm_nonneg _)
    exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hR) (by exact_mod_cast hRn.le)
      (by norm_num)
  refine (sum_le_sum hterm).trans ?_
  rw [← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg R) _)
  rcases le_or_gt R N with (hRN | hRN)
  · refine le_trans ?_ (hW N)
    rw [← sum_Ioc_consecutive _ (Nat.zero_le R) hRN]
    exact le_add_of_nonneg_left (sum_nonneg fun i _ => remWeight_nonneg f i)
  · rw [Ioc_eq_empty (by omega), sum_empty]
    exact le_trans (sum_nonneg fun i _ => remWeight_nonneg f i) (hW 0)

/-- **`Σ_{n ≤ y} |r_f(n)| ≤ W y^{3/4}`** (WS1 item 3, exponent `3/4`). -/
theorem rem_sum_le (f : ArithmeticFunction ℂ) (W : ℝ)
    (hW : ∀ N, ∑ n ∈ Ioc 0 N, remWeight f n ≤ W) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ‖remF f n‖ ≤ W * (N : ℝ) ^ (3 / 4 : ℝ) := by
  have hterm : ∀ n ∈ Ioc 0 N, ‖remF f n‖ ≤ remWeight f n * (N : ℝ) ^ (3 / 4 : ℝ) := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.mp hn).1
    have heq : ‖remF f n‖ = remWeight f n * (n : ℝ) ^ (3 / 4 : ℝ) := by
      rw [remWeight, mul_assoc, ← Real.rpow_add hn0, neg_add_cancel, Real.rpow_zero, mul_one]
    rw [heq]
    refine mul_le_mul_of_nonneg_left ?_ (remWeight_nonneg f n)
    exact Real.rpow_le_rpow hn0.le (by exact_mod_cast (mem_Ioc.mp hn).2) (by norm_num)
  refine (sum_le_sum hterm).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hW N) (Real.rpow_nonneg (Nat.cast_nonneg N) _)

end Remainder

section Induction

/-! ## Exercise 14.8 for `F = τ_f`: the induction

`F`, `G` stand for `τ_f` and `Λ_{τ_f}`. The hypotheses used are `|F| ⩽ τ_k`,
`|G| ⩽ kΛ`, the identity (14.2) for the pair, and the bound
`|Σ_{a⩽t} G(a)| ⩽ M′ t/(log t)^A` for `t ⩾ 2`. -/

variable {F G : ℕ → ℂ} {k : ℕ}

/-- The exponent `A′ = A − k + 1` of (14.31). -/
def aExp (k : ℕ) (A : ℝ) : ℝ := A - k + 1

/-- The split parameter `ε = 1/(8(k+1)2^{A′})`. -/
def epsK (k : ℕ) (A : ℝ) : ℝ := 1 / (8 * ((k : ℝ) + 1) * (2 : ℝ) ^ aExp k A)

/-- The constant of the range `a > N^ε`, where the hypothesis on `G` enters. -/
def cSec (k : ℕ) (A : ℝ) : ℝ := 2 ^ (k + 1) * (2 / epsK k A) ^ A

/-- The conditions on `N` under which the inductive step closes. -/
def GoodScale (k : ℕ) (A : ℝ) (N : ℕ) : Prop :=
  4 ≤ (N : ℝ) ^ epsK k A ∧ 8 * ((7 * (k : ℝ) + 1) * (2 : ℝ) ^ aExp k A) ≤ Real.log N ∧
    8 * Real.log N ^ aExp k A ≤ Real.log 2 ^ aExp k A * Real.sqrt N ∧
    Real.log N ^ aExp k A ≤ N

theorem aExp_ge_one (k : ℕ) (A : ℝ) (hA : (k : ℝ) ≤ A) : 1 ≤ aExp k A := by
  unfold aExp; linarith

theorem epsK_pos (k : ℕ) (A : ℝ) : 0 < epsK k A := by
  unfold epsK; positivity

theorem epsK_le (k : ℕ) (A : ℝ) (hA : (k : ℝ) ≤ A) : epsK k A ≤ 1 / 8 := by
  unfold epsK
  have h2 : (1 : ℝ) ≤ 2 ^ aExp k A :=
    Real.one_le_rpow (by norm_num) (by linarith [aExp_ge_one k A hA])
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

theorem epsK_mul (k : ℕ) (A : ℝ) : (k : ℝ) * epsK k A * 2 ^ aExp k A ≤ 1 / 8 := by
  unfold epsK
  have hT : (0 : ℝ) < 2 ^ aExp k A := by positivity
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have heq : (k : ℝ) * (1 / (8 * ((k : ℝ) + 1) * 2 ^ aExp k A)) * 2 ^ aExp k A =
      k / (8 * ((k : ℝ) + 1)) := by
    field_simp
  rw [heq, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem cSec_mul (k : ℕ) (A : ℝ) : cSec k A * (epsK k A / 2) ^ A = 2 ^ (k + 1) := by
  have hε := epsK_pos k A
  unfold cSec
  rw [mul_assoc, ← Real.mul_rpow (by positivity) (by positivity),
    show 2 / epsK k A * (epsK k A / 2) = (1 : ℝ) by field_simp, Real.one_rpow, mul_one]

theorem cSec_nonneg (k : ℕ) (A : ℝ) : 0 ≤ cSec k A := by
  have hε := epsK_pos k A
  unfold cSec; positivity

/-- The trivial bound `|S(N)| ⩽ N(1 + log N)^{k−1}`. -/
theorem norm_psum_le_trivial (hF : ∀ n, ‖F n‖ ≤ tauK k n) (hk : 1 ≤ k) (N : ℕ) :
    ‖psum F N‖ ≤ N * (1 + Real.log N) ^ (k - 1) :=
  (norm_sum_le _ _).trans ((sum_le_sum fun n _ => hF n).trans (sum_tauK_le k hk N))

theorem norm_psum_one_le (hF : ∀ n, ‖F n‖ ≤ tauK k n) : ‖psum F 1‖ ≤ 1 := by
  rw [psum_one]
  exact (hF 1).trans (le_of_eq (tauK_isMultiplicative k).map_one)

/-- `t/(log t)^A` decreases when the base of the logarithm is replaced by a smaller one. -/
theorem div_log_rpow_le {Y t : ℝ} (A : ℝ) (hA : 0 ≤ A) (hY : 1 < Y) (hYt : Y ≤ t) :
    t / Real.log t ^ A ≤ t / Real.log Y ^ A := by
  have hlY : 0 < Real.log Y := Real.log_pos hY
  exact div_le_div_of_nonneg_left (by linarith) (Real.rpow_pos_of_pos hlY A)
    (Real.rpow_le_rpow hlY.le (Real.log_le_log (by linarith) hYt) hA)

/-- **One inner sum**: `|Σ_{Y<a⩽N/b} G(a)| ⩽ 2M′(N/b)/(log Y)^A`. -/
theorem norm_sum_Ioc_le (M' A : ℝ) (hM : 0 ≤ M') (hA : 0 ≤ A)
    (hP : ∀ t : ℕ, 2 ≤ t → ‖∑ a ∈ Ioc 0 t, G a‖ ≤ M' * t / Real.log t ^ A)
    (N b Y : ℕ) (hY : 2 ≤ Y) :
    ‖∑ a ∈ Ioc Y (N / b), G a‖ ≤ 2 * M' * ((N : ℝ) / b) / Real.log Y ^ A := by
  have hY1 : (1 : ℝ) < Y := by exact_mod_cast (by omega : 1 < Y)
  have hlY : 0 < Real.log Y ^ A := Real.rpow_pos_of_pos (Real.log_pos hY1) A
  have hNb0 : (0 : ℝ) ≤ (N : ℝ) / b := by positivity
  rcases le_or_gt (N / b) Y with (h | h)
  · rw [Ioc_eq_empty (by omega), sum_empty, norm_zero]
    exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two hM) hNb0) hlY.le
  have hNb : (Y : ℝ) ≤ ((N / b : ℕ) : ℝ) := by exact_mod_cast h.le
  have hcast : ((N / b : ℕ) : ℝ) ≤ (N : ℝ) / b := Nat.cast_div_le
  have heq : ∑ a ∈ Ioc Y (N / b), G a = ∑ a ∈ Ioc 0 (N / b), G a - ∑ a ∈ Ioc 0 Y, G a := by
    rw [← sum_Ioc_consecutive G (Nat.zero_le Y) h.le, add_sub_cancel_left]
  rw [heq]
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖∑ a ∈ Ioc 0 (N / b), G a‖ ≤ M' * ((N : ℝ) / b) / Real.log Y ^ A := by
    refine (hP _ (by omega)).trans ?_
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((div_log_rpow_le A hA hY1 hNb).trans
      (div_le_div_of_nonneg_right hcast hlY.le)) hM
  have h2 : ‖∑ a ∈ Ioc 0 Y, G a‖ ≤ M' * ((N : ℝ) / b) / Real.log Y ^ A := by
    refine (hP _ hY).trans ?_
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hNb.trans hcast) hlY.le) hM
  have e : 2 * M' * ((N : ℝ) / b) / Real.log Y ^ A =
      M' * ((N : ℝ) / b) / Real.log Y ^ A + M' * ((N : ℝ) / b) / Real.log Y ^ A := by ring
  rw [e]
  exact add_le_add h1 h2

/-- **The range `a > Y`**: `|Σ_{b⩽N} F(b) Σ_{Y<a⩽N/b} G(a)| ⩽ 2M′N(1 + log N)^k/(log Y)^A`.
This is the only place where `M′` enters, linearly. -/
theorem second_sum_le (hF : ∀ n, ‖F n‖ ≤ tauK k n) (hk : 1 ≤ k) (M' A : ℝ) (hM : 0 ≤ M')
    (hA : 0 ≤ A) (hP : ∀ t : ℕ, 2 ≤ t → ‖∑ a ∈ Ioc 0 t, G a‖ ≤ M' * t / Real.log t ^ A)
    (N Y : ℕ) (hY : 2 ≤ Y) :
    ‖∑ b ∈ Ioc 0 N, F b * ∑ a ∈ Ioc Y (N / b), G a‖ ≤
      2 * M' * N * (1 + Real.log N) ^ k / Real.log Y ^ A := by
  have hY1 : (1 : ℝ) < Y := by exact_mod_cast (by omega : 1 < Y)
  have hlY : 0 < Real.log Y ^ A := Real.rpow_pos_of_pos (Real.log_pos hY1) A
  have hc : 0 ≤ 2 * M' * N / Real.log Y ^ A :=
    div_nonneg (mul_nonneg (mul_nonneg zero_le_two hM) (Nat.cast_nonneg N)) hlY.le
  refine (norm_sum_le _ _).trans ?_
  calc ∑ b ∈ Ioc 0 N, ‖F b * ∑ a ∈ Ioc Y (N / b), G a‖
      ≤ ∑ b ∈ Ioc 0 N, tauK k b * (2 * M' * ((N : ℝ) / b) / Real.log Y ^ A) := by
        refine sum_le_sum fun b _ => ?_
        rw [norm_mul]
        exact mul_le_mul (hF b) (norm_sum_Ioc_le M' A hM hA hP N b Y hY) (norm_nonneg _)
          (tauK_nonneg k b)
    _ = 2 * M' * N / Real.log Y ^ A * ∑ b ∈ Ioc 0 N, tauK k b / b := by
        rw [mul_sum]
        exact sum_congr rfl fun b _ => by ring
    _ ≤ 2 * M' * N / Real.log Y ^ A * (1 + Real.log N) ^ k :=
        mul_le_mul_of_nonneg_left (sum_tauK_div_le k hk N) hc
    _ = 2 * M' * N * (1 + Real.log N) ^ k / Real.log Y ^ A := by ring

/-- **The range `a ⩽ Y`**, by the inductive hypothesis at `N/a`. -/
theorem first_sum_le (hG : ∀ n, ‖G n‖ ≤ k * Λ n) (A' B L : ℝ) (hA' : 0 ≤ A') (hB : 0 ≤ B)
    (hL : 0 < L) (N Y : ℕ) (hY : 1 ≤ Y)
    (hlow : ∀ a ∈ Ioc 0 Y, 2 ≤ a → 2 ≤ N / a ∧ N / a < N ∧ L ≤ Real.log ((N / a : ℕ) : ℝ))
    (IH : ∀ m, 2 ≤ m → m < N → ‖psum F m‖ ≤ B * m / Real.log m ^ A') :
    ‖∑ a ∈ Ioc 0 Y, G a * psum F (N / a)‖ ≤
      k * B * N * (Real.log Y + (Real.log 4 + 4)) / L ^ A' := by
  have hLA : 0 < L ^ A' := Real.rpow_pos_of_pos hL A'
  have hc : 0 ≤ k * B * N / L ^ A' :=
    div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hB) (Nat.cast_nonneg N)) hLA.le
  have hterm : ∀ a ∈ Ioc 0 Y, ‖G a * psum F (N / a)‖ ≤ k * B * N / L ^ A' * (Λ a / a) := by
    intro a ha
    rw [norm_mul]
    rcases Nat.lt_or_ge a 2 with (h1 | h2)
    · have : a = 1 := by have := (mem_Ioc.mp ha).1; omega
      subst this
      have hG1 : ‖G 1‖ = 0 := le_antisymm (by simpa using hG 1) (norm_nonneg _)
      simp [hG1]
    obtain ⟨hNa2, hNaN, hLa⟩ := hlow a ha h2
    have hlogpos : 0 < Real.log ((N / a : ℕ) : ℝ) := hL.trans_le hLa
    have hden : L ^ A' ≤ Real.log ((N / a : ℕ) : ℝ) ^ A' := Real.rpow_le_rpow hL.le hLa hA'
    have hcast : ((N / a : ℕ) : ℝ) ≤ (N : ℝ) / a := Nat.cast_div_le
    have hS : ‖psum F (N / a)‖ ≤ B * ((N : ℝ) / a) / L ^ A' := by
      refine (IH _ hNa2 hNaN).trans ?_
      calc B * ((N / a : ℕ) : ℝ) / Real.log ((N / a : ℕ) : ℝ) ^ A'
          ≤ B * ((N : ℝ) / a) / Real.log ((N / a : ℕ) : ℝ) ^ A' :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcast hB)
              (Real.rpow_pos_of_pos hlogpos _).le
        _ ≤ B * ((N : ℝ) / a) / L ^ A' :=
            div_le_div_of_nonneg_left (mul_nonneg hB (by positivity)) hLA hden
    calc ‖G a‖ * ‖psum F (N / a)‖ ≤ (k * Λ a) * (B * ((N : ℝ) / a) / L ^ A') :=
          mul_le_mul (hG a) hS (norm_nonneg _)
            (mul_nonneg (Nat.cast_nonneg k) vonMangoldt_nonneg)
      _ = k * B * N / L ^ A' * (Λ a / a) := by ring
  refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans ?_)
  rw [← mul_sum]
  calc k * B * N / L ^ A' * ∑ a ∈ Ioc 0 Y, Λ a / a
      ≤ k * B * N / L ^ A' * (Real.log Y + (Real.log 4 + 4)) :=
        mul_le_mul_of_nonneg_left (sum_vonMangoldt_div_le Y hY) hc
    _ = k * B * N * (Real.log Y + (Real.log 4 + 4)) / L ^ A' := by ring

/-- **The log weight**: `S(N) log N = Σ_{n⩽N} F(n) log n + Σ_{1⩽m<N} S(m)(log(m+1) − log m)`,
the discrete form of `S(x) log x = Σ F(n) log n + ∫_1^x S(t)/t dt`. -/
theorem psum_mul_log_eq (F : ℕ → ℂ) (N : ℕ) :
    psum F N * (Real.log N : ℂ) = ∑ n ∈ Ioc 0 N, F n * (Real.log n : ℂ) +
      ∑ m ∈ Ico 1 N, psum F m * ((Real.log (m + 1 : ℕ) : ℂ) - Real.log m) := by
  have h := sum_mul_sub_eq F (fun n => Real.log n) N
  rw [← h, psum, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun n _ => by ring

/-- **The splitting of (14.2) at `Y`**, for an abstract pair `F`, `G`. -/
theorem sum_split_swap (F G : ℕ → ℂ) (N Y : ℕ) (hY : Y ≤ N) :
    ∑ a ∈ Ioc 0 N, G a * psum F (N / a) =
      ∑ a ∈ Ioc 0 Y, G a * psum F (N / a) +
        ∑ b ∈ Ioc 0 N, F b * ∑ a ∈ Ioc Y (N / b), G a := by
  rw [← sum_Ioc_consecutive _ (Nat.zero_le Y) hY]
  congr 1
  simp only [psum, mul_sum]
  rw [sum_Ioc_swap N Y (fun a b => G a * F b)]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by ring

theorem norm_log_succ_sub_le (m : ℕ) (hm : 1 ≤ m) :
    ‖((Real.log ((m + 1 : ℕ) : ℝ) : ℂ) - (Real.log (m : ℝ) : ℂ))‖ ≤ 1 / m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg
    (sub_nonneg.mpr (Real.log_le_log hm0 (by push_cast; linarith)))]
  rw [← Real.log_div hm1.ne' hm0.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hm1 hm0)).trans (le_of_eq ?_)
  rw [Nat.cast_succ, add_div, div_self hm0.ne', add_sub_cancel_left]

/-- **The integral term**: `|Σ_{1⩽m<N} S(m)(log(m+1) − log m)| ⩽ 1 + B Σ_{2⩽m<N} (log m)^{−A′}`. -/
theorem integral_term_le (hF1 : ‖psum F 1‖ ≤ 1) (A' B : ℝ) (hB : 0 ≤ B) (N : ℕ)
    (IH : ∀ m, 2 ≤ m → m < N → ‖psum F m‖ ≤ B * m / Real.log m ^ A') :
    ‖∑ m ∈ Ico 1 N, psum F m * ((Real.log (m + 1 : ℕ) : ℂ) - Real.log m)‖ ≤
      1 + B * ∑ m ∈ Ico 2 N, 1 / Real.log m ^ A' := by
  rcases Nat.lt_or_ge N 2 with (hN | hN)
  · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.Ico_eq_empty_of_le (by omega)]
    simp
  rw [sum_eq_sum_Ico_succ_bot (by omega : 1 < N)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    have h1 := norm_log_succ_sub_le 1 le_rfl
    rw [Nat.cast_one, div_one] at h1
    calc ‖psum F 1‖ * _ ≤ 1 * 1 := mul_le_mul hF1 h1 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
    obtain ⟨hm2, hmN⟩ := mem_Ico.mp hm
    rw [norm_mul]
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hlm : 0 ≤ Real.log m ^ A' :=
      Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))) _
    calc ‖psum F m‖ * ‖((Real.log ((m + 1 : ℕ) : ℝ) : ℂ) - (Real.log (m : ℝ) : ℂ))‖
        ≤ (B * m / Real.log m ^ A') * (1 / m) :=
          mul_le_mul (IH m (by omega) hmN) (norm_log_succ_sub_le m (by omega)) (norm_nonneg _)
            (div_nonneg (mul_nonneg hB hm0.le) hlm)
      _ = B * (1 / Real.log m ^ A') := by field_simp

/-- `Σ_{2⩽m<N} (log m)^{−A′} ⩽ √N/(log 2)^{A′} + 2^{A′}N/(log N)^{A′}`, by splitting at `m² ⩽ N`. -/
theorem sum_inv_log_rpow_le (A' : ℝ) (hA' : 0 ≤ A') (N : ℕ) (hN : 2 ≤ N) :
    ∑ m ∈ Ico 2 N, 1 / Real.log m ^ A' ≤
      Real.sqrt N / Real.log 2 ^ A' + 2 ^ A' * N / Real.log N ^ A' := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hterm : ∀ m ∈ Ico 2 N, 1 / Real.log m ^ A' ≤
      (if m * m ≤ N then 1 / Real.log 2 ^ A' else 0) + 2 ^ A' / Real.log N ^ A' := by
    intro m hm
    obtain ⟨hm2, -⟩ := mem_Ico.mp hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hlm2 : Real.log 2 ≤ Real.log m := Real.log_le_log two_pos (by exact_mod_cast hm2)
    have hq : 0 ≤ 2 ^ A' / Real.log N ^ A' :=
      div_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hlN.le _)
    split_ifs with h
    · have : 1 / Real.log m ^ A' ≤ 1 / Real.log 2 ^ A' :=
        one_div_le_one_div_of_le (Real.rpow_pos_of_pos hl2 _)
          (Real.rpow_le_rpow hl2.le hlm2 hA')
      linarith
    · have hlt : (N : ℝ) ≤ (m : ℝ) * m := by exact_mod_cast (not_le.mp h).le
      have hlog : Real.log N / 2 ≤ Real.log m := by
        have := Real.log_le_log hNpos hlt
        rw [Real.log_mul hm0.ne' hm0.ne'] at this
        linarith
      have hpos : 0 < Real.log N / 2 := by linarith
      calc 1 / Real.log m ^ A' ≤ 1 / (Real.log N / 2) ^ A' :=
            one_div_le_one_div_of_le (Real.rpow_pos_of_pos hpos _)
              (Real.rpow_le_rpow hpos.le hlog hA')
        _ = 2 ^ A' / Real.log N ^ A' := by
            rw [Real.div_rpow hlN.le zero_le_two, one_div_div]
        _ ≤ 0 + 2 ^ A' / Real.log N ^ A' := by rw [zero_add]
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, Nat.card_Ico]
  have hsub : (Ico 2 N).filter (fun m => m * m ≤ N) ⊆ Icc 1 (Nat.sqrt N) := by
    intro m hm
    rw [mem_filter, mem_Ico] at hm
    rw [mem_Icc]
    exact ⟨by omega, Nat.le_sqrt.mpr hm.2⟩
  have hcard : (((Ico 2 N).filter (fun m => m * m ≤ N)).card : ℝ) ≤ Real.sqrt N := by
    have h := card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h
    exact (by exact_mod_cast h : (((Ico 2 N).filter (fun m => m * m ≤ N)).card : ℝ) ≤
      Nat.sqrt N).trans Real.nat_sqrt_le_real_sqrt
  have hNsub : ((N - 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 2
  have hc1 : 0 ≤ 1 / Real.log 2 ^ A' := one_div_nonneg.mpr (Real.rpow_nonneg hl2.le _)
  have hc2 : 0 ≤ 2 ^ A' / Real.log N ^ A' :=
    div_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hlN.le _)
  calc _ ≤ Real.sqrt N * (1 / Real.log 2 ^ A') + (N : ℝ) * (2 ^ A' / Real.log N ^ A') :=
        add_le_add (mul_le_mul_of_nonneg_right hcard hc1) (mul_le_mul_of_nonneg_right hNsub hc2)
    _ = _ := by ring

/-- **The scale `Y = ⌊N^ε⌋`**: the facts the inductive step uses, all from `N^ε ⩾ 4`. -/
theorem floor_rpow_facts (ε : ℝ) (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) (N : ℕ)
    (hN : 4 ≤ (N : ℝ) ^ ε) :
    2 ≤ ⌊(N : ℝ) ^ ε⌋₊ ∧ ⌊(N : ℝ) ^ ε⌋₊ ≤ N ∧
      Real.log (⌊(N : ℝ) ^ ε⌋₊ : ℝ) ≤ ε * Real.log N ∧
      ε / 2 * Real.log N ≤ Real.log (⌊(N : ℝ) ^ ε⌋₊ : ℝ) ∧ 1 < Real.log N ∧
      ∀ a ∈ Ioc 0 ⌊(N : ℝ) ^ ε⌋₊, 2 ≤ N / a ∧
        (1 - 2 * ε) * Real.log N ≤ Real.log ((N / a : ℕ) : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := by
    intro h
    rw [h, Real.zero_rpow hε.ne'] at hN
    norm_num at hN
  have hNpos : (0 : ℝ) < N := lt_of_le_of_ne (Nat.cast_nonneg N) (Ne.symm hN0)
  have hN1 : (1 : ℝ) ≤ N := by
    have : 0 < N := by exact_mod_cast hNpos
    exact_mod_cast this
  have hNeN : (N : ℝ) ^ ε ≤ N := by
    simpa using Real.rpow_le_rpow_of_exponent_le hN1 (by linarith : ε ≤ 1)
  have hlogNε : Real.log ((N : ℝ) ^ ε) = ε * Real.log N := Real.log_rpow hNpos ε
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hεlog : 2 * Real.log 2 ≤ ε * Real.log N := by
    rw [← hlog4, ← hlogNε]
    exact Real.log_le_log (by norm_num) hN
  have hlogN1 : 1 < Real.log N := by
    have h4 : 1 < Real.log 4 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    exact h4.trans_le (Real.log_le_log (by norm_num) (by linarith))
  have hYle : ((⌊(N : ℝ) ^ ε⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) ^ ε :=
    Nat.floor_le (Real.rpow_nonneg hNpos.le ε)
  have hYgt : (N : ℝ) ^ ε - 1 < ((⌊(N : ℝ) ^ ε⌋₊ : ℕ) : ℝ) := Nat.sub_one_lt_floor _
  have hY2 : 2 ≤ ⌊(N : ℝ) ^ ε⌋₊ := by
    have h : (1 : ℝ) < ((⌊(N : ℝ) ^ ε⌋₊ : ℕ) : ℝ) := by linarith
    have : 1 < ⌊(N : ℝ) ^ ε⌋₊ := by exact_mod_cast h
    omega
  have hYpos : (0 : ℝ) < ((⌊(N : ℝ) ^ ε⌋₊ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < ⌊(N : ℝ) ^ ε⌋₊)
  refine ⟨hY2, ?_, ?_, ?_, hlogN1, ?_⟩
  · exact_mod_cast hYle.trans hNeN
  · rw [← hlogNε]
    exact Real.log_le_log hYpos hYle
  · have hpos : (0 : ℝ) < (N : ℝ) ^ ε / 2 := by linarith
    have h' := Real.log_le_log hpos (by linarith : (N : ℝ) ^ ε / 2 ≤ ((⌊(N : ℝ) ^ ε⌋₊ : ℕ) : ℝ))
    rw [Real.log_div (show (0 : ℝ) < (N : ℝ) ^ ε by linarith).ne' (by norm_num), hlogNε] at h'
    linarith
  · intro a ha
    obtain ⟨ha0, haY⟩ := mem_Ioc.mp ha
    have ha1 : (0 : ℝ) < a := by exact_mod_cast ha0
    have haε : (a : ℝ) ≤ (N : ℝ) ^ ε :=
      (by exact_mod_cast haY : (a : ℝ) ≤ ((⌊(N : ℝ) ^ ε⌋₊ : ℕ) : ℝ)).trans hYle
    have hrest : (N : ℝ) ^ (1 - ε) = N / (N : ℝ) ^ ε := by
      rw [Real.rpow_sub hNpos, Real.rpow_one]
    have h1ε : (N : ℝ) ^ ε ≤ (N : ℝ) ^ (1 - ε) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have hdiv : (N : ℝ) ^ (1 - ε) ≤ (N : ℝ) / a := by
      rw [hrest]
      exact div_le_div_of_nonneg_left hNpos.le ha1 haε
    have hfl := Nat.sub_one_lt_floor ((N : ℝ) / a)
    rw [Nat.floor_div_eq_div] at hfl
    have hNa : (N : ℝ) ^ (1 - ε) / 2 ≤ ((N / a : ℕ) : ℝ) := by linarith
    refine ⟨?_, ?_⟩
    · have h : (1 : ℝ) < ((N / a : ℕ) : ℝ) := by linarith
      have : 1 < N / a := by exact_mod_cast h
      omega
    · have hpos : (0 : ℝ) < (N : ℝ) ^ (1 - ε) / 2 := by linarith
      have h' := Real.log_le_log hpos hNa
      rw [Real.log_div (show (0 : ℝ) < (N : ℝ) ^ (1 - ε) by linarith).ne' (by norm_num),
        Real.log_rpow hNpos] at h'
      have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      nlinarith

/-- **The inductive step.** -/
theorem step_bound (hk : 1 ≤ k) (A : ℝ) (hA : (k : ℝ) ≤ A) (M' : ℝ) (hM : 0 ≤ M')
    (hF : ∀ n, ‖F n‖ ≤ tauK k n) (hG : ∀ n, ‖G n‖ ≤ k * Λ n)
    (hlog : ∀ N, ∑ n ∈ Ioc 0 N, F n * (Real.log n : ℂ) = ∑ a ∈ Ioc 0 N, G a * psum F (N / a))
    (hP : ∀ t : ℕ, 2 ≤ t → ‖∑ a ∈ Ioc 0 t, G a‖ ≤ M' * t / Real.log t ^ A)
    (N : ℕ) (hgood : GoodScale k A N) (B : ℝ) (hB : 2 * (cSec k A * M' + 1) ≤ B)
    (IH : ∀ m, 2 ≤ m → m < N → ‖psum F m‖ ≤ B * m / Real.log m ^ aExp k A) :
    ‖psum F N‖ ≤ B * N / Real.log N ^ aExp k A := by
  obtain ⟨hN4, hG1, hG2, hG3⟩ := hgood
  have hε := epsK_pos k A
  have hε8 := epsK_le k A hA
  have ha1 := aExp_ge_one k A hA
  have hA0 : 0 ≤ A := le_trans (Nat.cast_nonneg k) hA
  obtain ⟨hY2, hYN, hlogY, hlogY', hℓ1, hlow⟩ := floor_rpow_facts (epsK k A) hε (by linarith) N hN4
  generalize hYdef : ⌊(N : ℝ) ^ epsK k A⌋₊ = Y at hY2 hYN hlogY hlogY' hlow
  have hℓ : 0 < Real.log N := by linarith
  have hN2 : 2 ≤ N := hY2.trans hYN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hB0 : 0 ≤ B := by
    have : 0 ≤ cSec k A * M' := mul_nonneg (cSec_nonneg k A) hM
    linarith
  have hT : (0 : ℝ) < 2 ^ aExp k A := by positivity
  have hPa : 0 < Real.log N ^ aExp k A := Real.rpow_pos_of_pos hℓ _
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL2 : 0 < Real.log 2 ^ aExp k A := Real.rpow_pos_of_pos hl2 _
  -- the identity and the triangle inequality
  have hid : psum F N * (Real.log N : ℂ) =
      (∑ a ∈ Ioc 0 Y, G a * psum F (N / a) + ∑ b ∈ Ioc 0 N, F b * ∑ a ∈ Ioc Y (N / b), G a) +
      ∑ m ∈ Ico 1 N, psum F m * ((Real.log (m + 1 : ℕ) : ℂ) - Real.log m) := by
    rw [psum_mul_log_eq, hlog, sum_split_swap F G N Y hYN]
  have hnorm : ‖psum F N‖ * Real.log N ≤
      ‖∑ a ∈ Ioc 0 Y, G a * psum F (N / a)‖ +
      ‖∑ b ∈ Ioc 0 N, F b * ∑ a ∈ Ioc Y (N / b), G a‖ +
      ‖∑ m ∈ Ico 1 N, psum F m * ((Real.log (m + 1 : ℕ) : ℂ) - Real.log m)‖ := by
    have h := congrArg norm hid
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hℓ.le] at h
    rw [h]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  -- the range a ≤ Y
  have hLpos : 0 < (1 - 2 * epsK k A) * Real.log N := by nlinarith
  have hfirst := first_sum_le (F := F) hG (aExp k A) B ((1 - 2 * epsK k A) * Real.log N)
    (by linarith) hB0 hLpos N Y (by omega)
    (fun a ha h2 => ⟨(hlow a ha).1, Nat.div_lt_self (by omega) (by omega), (hlow a ha).2⟩) IH
  have hLa : Real.log N ^ aExp k A ≤ 2 ^ aExp k A * ((1 - 2 * epsK k A) * Real.log N) ^ aExp k A := by
    have h := Real.rpow_le_rpow (by linarith) (by nlinarith :
      Real.log N / 2 ≤ (1 - 2 * epsK k A) * Real.log N) (by linarith : 0 ≤ aExp k A)
    rw [Real.div_rpow hℓ.le zero_le_two, div_le_iff₀ hT] at h
    linarith
  have hLApos := Real.rpow_pos_of_pos hLpos (aExp k A)
  have hlog4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith
  have hlogY0 : 0 ≤ Real.log (Y : ℝ) := Real.log_natCast_nonneg Y
  have hA1 : ‖∑ a ∈ Ioc 0 Y, G a * psum F (N / a)‖ * Real.log N ^ aExp k A ≤
      B * N * (Real.log N / 8) + B * N * (7 * k * 2 ^ aExp k A) := by
    have hkBN : 0 ≤ k * B * N := mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hB0) hNpos.le
    calc ‖∑ a ∈ Ioc 0 Y, G a * psum F (N / a)‖ * Real.log N ^ aExp k A
        ≤ (k * B * N * (Real.log Y + (Real.log 4 + 4)) /
            ((1 - 2 * epsK k A) * Real.log N) ^ aExp k A) *
          (2 ^ aExp k A * ((1 - 2 * epsK k A) * Real.log N) ^ aExp k A) :=
          mul_le_mul hfirst hLa hPa.le (div_nonneg (mul_nonneg hkBN (by
            have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4); linarith)) hLApos.le)
      _ = k * B * N * (Real.log Y + (Real.log 4 + 4)) * 2 ^ aExp k A := by
          field_simp
      _ ≤ k * B * N * (epsK k A * Real.log N + 7) * 2 ^ aExp k A := by
          gcongr
          linarith
      _ ≤ B * N * (Real.log N / 8) + B * N * (7 * k * 2 ^ aExp k A) := by
          have h := mul_le_mul_of_nonneg_left (epsK_mul k A)
            (mul_nonneg (mul_nonneg hB0 hNpos.le) hℓ.le)
          nlinarith
  -- the range a > Y
  have hsecond := second_sum_le (G := G) hF hk M' A hM hA0 hP N Y hY2
  have hA2 : ‖∑ b ∈ Ioc 0 N, F b * ∑ a ∈ Ioc Y (N / b), G a‖ * Real.log N ^ aExp k A ≤
      cSec k A * M' * N * Real.log N := by
    have hY1 : (1 : ℝ) < Y := by exact_mod_cast (by omega : 1 < Y)
    have hlY : 0 < Real.log (Y : ℝ) ^ A := Real.rpow_pos_of_pos (Real.log_pos hY1) A
    have hYA : (epsK k A / 2) ^ A * Real.log N ^ A ≤ Real.log (Y : ℝ) ^ A := by
      rw [← Real.mul_rpow (by positivity) hℓ.le]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hA0
    have hpow : Real.log N ^ k * Real.log N ^ aExp k A = Real.log N ^ A * Real.log N := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hℓ, ← Real.rpow_add_one hℓ.ne']
      congr 1
      unfold aExp
      ring
    have hc := cSec_mul k A
    have h1l : (1 + Real.log N) ^ k ≤ 2 ^ k * Real.log N ^ k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith) (by linarith) k
    have hc0 : 0 ≤ cSec k A * M' * N * Real.log N :=
      mul_nonneg (mul_nonneg (mul_nonneg (cSec_nonneg k A) hM) hNpos.le) hℓ.le
    refine (mul_le_mul_of_nonneg_right hsecond hPa.le).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hlY]
    calc 2 * M' * N * (1 + Real.log N) ^ k * Real.log N ^ aExp k A
        ≤ 2 * M' * N * (2 ^ k * Real.log N ^ k) * Real.log N ^ aExp k A := by
          gcongr
      _ = 2 ^ (k + 1) * M' * N * Real.log N * Real.log N ^ A := by
          linear_combination (2 * M' * N * 2 ^ k) * hpow
      _ = cSec k A * M' * N * Real.log N * ((epsK k A / 2) ^ A * Real.log N ^ A) := by
          linear_combination (-(M' * N * Real.log N * Real.log N ^ A)) * hc
      _ ≤ cSec k A * M' * N * Real.log N * Real.log (Y : ℝ) ^ A :=
          mul_le_mul_of_nonneg_left hYA hc0
  -- the integral term
  have hint := integral_term_le (norm_psum_one_le hF) (aExp k A) B hB0 N IH
  have hsum := sum_inv_log_rpow_le (aExp k A) (by linarith) N hN2
  have hA3 : ‖∑ m ∈ Ico 1 N, psum F m * ((Real.log (m + 1 : ℕ) : ℂ) - Real.log m)‖ *
      Real.log N ^ aExp k A ≤ N + B * (N / 8) + B * (2 ^ aExp k A * N) := by
    have hint' : ‖∑ m ∈ Ico 1 N, psum F m * ((Real.log (m + 1 : ℕ) : ℂ) - Real.log m)‖ ≤
        1 + B * (Real.sqrt N / Real.log 2 ^ aExp k A +
          2 ^ aExp k A * N / Real.log N ^ aExp k A) :=
      hint.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum hB0))
    have heq : (1 + B * (Real.sqrt N / Real.log 2 ^ aExp k A +
          2 ^ aExp k A * N / Real.log N ^ aExp k A)) * Real.log N ^ aExp k A =
        Real.log N ^ aExp k A +
          B * (Real.sqrt N * Real.log N ^ aExp k A / Real.log 2 ^ aExp k A) +
          B * (2 ^ aExp k A * N) := by
      field_simp
      ring
    have hq : Real.sqrt N * Real.log N ^ aExp k A / Real.log 2 ^ aExp k A ≤ N / 8 := by
      rw [div_le_iff₀ hL2]
      have hs := Real.mul_self_sqrt hNpos.le
      have h := mul_le_mul_of_nonneg_left hG2 (Real.sqrt_nonneg (N : ℝ))
      nlinarith
    have hBq := mul_le_mul_of_nonneg_left hq hB0
    calc _ ≤ (1 + B * (Real.sqrt N / Real.log 2 ^ aExp k A +
          2 ^ aExp k A * N / Real.log N ^ aExp k A)) * Real.log N ^ aExp k A :=
          mul_le_mul_of_nonneg_right hint' hPa.le
      _ ≤ N + B * (N / 8) + B * (2 ^ aExp k A * N) := by
          rw [heq]
          linarith
  -- assembly
  have hX := mul_le_mul_of_nonneg_right hnorm hPa.le
  rw [add_mul, add_mul] at hX
  have hm1 := mul_le_mul_of_nonneg_left hG1 (mul_nonneg hB0 hNpos.le)
  have hm2 : B * N ≤ B * N * Real.log N := by
    have := mul_le_mul_of_nonneg_left hℓ1.le (mul_nonneg hB0 hNpos.le)
    linarith
  have hm3 : (N : ℝ) ≤ N * Real.log N := by
    have := mul_le_mul_of_nonneg_left hℓ1.le hNpos.le
    linarith
  have hm4 := mul_le_mul_of_nonneg_right hB (mul_nonneg hNpos.le hℓ.le)
  have hBNl : 0 ≤ B * N * Real.log N := mul_nonneg (mul_nonneg hB0 hNpos.le) hℓ.le
  have hfin : ‖psum F N‖ * Real.log N ^ aExp k A * Real.log N ≤ B * N * Real.log N := by
    linarith
  rw [le_div_iff₀ hPa]
  exact le_of_mul_le_mul_right hfin hℓ


/-- **The threshold**: every condition of `GoodScale` holds for all large `N`. -/
theorem eventually_goodScale (k : ℕ) (A : ℝ) (hA : (k : ℝ) ≤ A) :
    ∀ᶠ N : ℕ in Filter.atTop, GoodScale k A N := by
  have hε := epsK_pos k A
  have ha := aExp_ge_one k A hA
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc : 0 < Real.log 2 ^ aExp k A / 8 := by positivity
  have h1 : ∀ᶠ x : ℝ in Filter.atTop, 4 ≤ x ^ epsK k A :=
    (tendsto_rpow_atTop hε).eventually_ge_atTop 4
  have h2 : ∀ᶠ x : ℝ in Filter.atTop, 8 * ((7 * (k : ℝ) + 1) * 2 ^ aExp k A) ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  have h3 := (isLittleO_log_rpow_rpow_atTop (aExp k A) (by norm_num : (0 : ℝ) < 1 / 2)).bound hc
  have h4 := (isLittleO_log_rpow_rpow_atTop (aExp k A) zero_lt_one).bound zero_lt_one
  have h5 : ∀ᶠ x : ℝ in Filter.atTop, 1 ≤ x := Filter.eventually_ge_atTop 1
  have hall : ∀ᶠ x : ℝ in Filter.atTop, 4 ≤ x ^ epsK k A ∧
      8 * ((7 * (k : ℝ) + 1) * 2 ^ aExp k A) ≤ Real.log x ∧
      8 * Real.log x ^ aExp k A ≤ Real.log 2 ^ aExp k A * Real.sqrt x ∧
      Real.log x ^ aExp k A ≤ x := by
    filter_upwards [h1, h2, h3, h4, h5] with x hx1 hx2 hx3 hx4 hx5
    have hlx : 0 ≤ Real.log x := Real.log_nonneg hx5
    have hx0 : 0 ≤ x := by linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlx _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)] at hx3
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlx _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)] at hx4
    refine ⟨hx1, hx2, ?_, ?_⟩
    · rw [Real.sqrt_eq_rpow]
      linarith
    · simpa using hx4
  exact (tendsto_natCast_atTop_atTop.eventually hall).mono fun N hN => hN

/-- **Exercise 14.8 for `F = τ_f`**: the bound `|S(N)| ⩽ (c₁M′ + c₂) N/(log N)^{A−k+1}` for
every `N ⩾ 2`, with `c₁`, `c₂` depending only on `k` and `A`. The base case uses the trivial
bound below the threshold of `eventually_goodScale`; the step is `step_bound`. -/
theorem tau_sum_bound (k : ℕ) (hk : 1 ≤ k) (A : ℝ) (hA : (k : ℝ) ≤ A) :
    ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ ∀ (F G : ℕ → ℂ) (M' : ℝ), 0 ≤ M' →
      (∀ n, ‖F n‖ ≤ tauK k n) → (∀ n, ‖G n‖ ≤ k * Λ n) →
      (∀ N, ∑ n ∈ Ioc 0 N, F n * (Real.log n : ℂ) = ∑ a ∈ Ioc 0 N, G a * psum F (N / a)) →
      (∀ t : ℕ, 2 ≤ t → ‖∑ a ∈ Ioc 0 t, G a‖ ≤ M' * t / Real.log t ^ A) →
      ∀ N : ℕ, 2 ≤ N → ‖psum F N‖ ≤ (c₁ * M' + c₂) * N / Real.log N ^ aExp k A := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (eventually_goodScale k A hA)
  have ha := aExp_ge_one k A hA
  have hl1 : 0 < Real.log (max N₀ 2 : ℕ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < max N₀ 2))
  have hB₀ : 0 ≤ (1 + Real.log (max N₀ 2 : ℕ)) ^ (k - 1) * Real.log (max N₀ 2 : ℕ) ^ aExp k A :=
    mul_nonneg (pow_nonneg (by linarith) _) (Real.rpow_nonneg hl1.le _)
  refine ⟨2 * cSec k A, 2 + (1 + Real.log (max N₀ 2 : ℕ)) ^ (k - 1) *
    Real.log (max N₀ 2 : ℕ) ^ aExp k A, mul_nonneg zero_le_two (cSec_nonneg k A),
    by linarith, ?_⟩
  intro F G M' hM hF hG hlog hP N hN
  have hcM := mul_nonneg (mul_nonneg zero_le_two (cSec_nonneg k A)) hM
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  by_cases hNN : N < max N₀ 2
  · have hℓ : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hℓ₁ : Real.log N ≤ Real.log (max N₀ 2 : ℕ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) (by exact_mod_cast hNN.le)
    have hPa := Real.rpow_pos_of_pos hℓ (aExp k A)
    rw [le_div_iff₀ hPa]
    calc ‖psum F N‖ * Real.log N ^ aExp k A
        ≤ (N * (1 + Real.log N) ^ (k - 1)) * Real.log N ^ aExp k A :=
          mul_le_mul_of_nonneg_right (norm_psum_le_trivial hF hk N) hPa.le
      _ = N * ((1 + Real.log N) ^ (k - 1) * Real.log N ^ aExp k A) := by ring
      _ ≤ N * ((1 + Real.log (max N₀ 2 : ℕ)) ^ (k - 1) *
            Real.log (max N₀ 2 : ℕ) ^ aExp k A) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
          exact mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) _)
            (Real.rpow_le_rpow hℓ.le hℓ₁ (by linarith)) hPa.le (pow_nonneg (by linarith) _)
      _ ≤ (2 * cSec k A * M' + (2 + (1 + Real.log (max N₀ 2 : ℕ)) ^ (k - 1) *
            Real.log (max N₀ 2 : ℕ) ^ aExp k A)) * N := by
          have h0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
          nlinarith
  · rw [not_lt] at hNN
    refine step_bound hk A hA M' hM hF hG hlog hP N (hN₀ N (le_trans (le_max_left _ _) hNN))
      _ ?_ fun m hm2 hmN => ih m hmN hm2
    linarith

theorem one_le_two_mul_log_two : 1 ≤ 2 * Real.log 2 := by
  have h4 : 1 < Real.log 4 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h4
  push_cast at h4
  linarith

end Induction

section Endpoint

/-! ## From the prime sum to `Λ_{τ_f}`, from `τ_f` back to `f`, and Exercise 14.8 -/

/-- **The partial sums of `Λ_{τ_f}`**: the prime sum, plus the prime powers `p^m`, `m ⩾ 2`,
which contribute at most `k(ψ − θ)(t) ⩽ 2k√t log t`. -/
theorem lamTau_partial_sum_le (k : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ cP : ℝ, 0 ≤ cP ∧ ∀ (f : ArithmeticFunction ℂ) (M : ℝ), (∀ p, p.Prime → ‖f p‖ ≤ k) →
      (∀ x : ℝ, 2 ≤ x →
        ‖∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, f p * (Real.log p : ℂ)‖ ≤
          M * x / Real.log x ^ A) →
      ∀ t : ℕ, 2 ≤ t → ‖∑ a ∈ Ioc 0 t, lamTau f a‖ ≤ (M + cP) * t / Real.log t ^ A := by
  refine ⟨2 * k * (2 * (A + 1)) ^ (A + 1), by positivity, fun f M hfk hpr t ht => ?_⟩
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hℓ : 0 < Real.log t := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
  have hPa := Real.rpow_pos_of_pos hℓ A
  rw [← sum_filter_add_sum_filter_not (Ioc 0 t) Nat.Prime]
  have hprime : ∑ a ∈ (Ioc 0 t).filter Nat.Prime, lamTau f a =
      ∑ p ∈ (Icc 1 ⌊(t : ℝ)⌋₊).filter Nat.Prime, f p * (Real.log p : ℂ) := by
    rw [Nat.floor_natCast, ← Ioc_zero_eq_Icc]
    refine sum_congr rfl fun p hp => ?_
    simpa using lamTau_prime_pow f (mem_filter.mp hp).2 one_ne_zero
  have hnot : ‖∑ a ∈ (Ioc 0 t).filter (fun a => ¬ a.Prime), lamTau f a‖ ≤
      k * (2 * Real.sqrt t * Real.log t) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ a ∈ (Ioc 0 t).filter (fun a => ¬ a.Prime), ‖lamTau f a‖
        ≤ ∑ a ∈ (Ioc 0 t).filter (fun a => ¬ a.Prime), k * Λ a :=
          sum_le_sum fun a _ => norm_lamTau_le f k hfk a
      _ = k * (Chebyshev.psi t - Chebyshev.theta t) := by
          rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, mul_sum]
      _ ≤ k * (2 * Real.sqrt t * Real.log t) :=
          mul_le_mul_of_nonneg_left
            (Chebyshev.psi_sub_theta_le (by exact_mod_cast (by omega : 1 ≤ t)))
            (Nat.cast_nonneg k)
  have hsmall : (k : ℝ) * (2 * Real.sqrt t * Real.log t) ≤
      2 * k * (2 * (A + 1)) ^ (A + 1) * t / Real.log t ^ A := by
    rw [le_div_iff₀ hPa]
    have hlr := log_rpow_le t (A + 1) (1 / 2) (by exact_mod_cast (by omega : 1 ≤ t))
      (by linarith) (by norm_num)
    rw [show (A + 1) / (1 / 2 : ℝ) = 2 * (A + 1) by ring, ← Real.sqrt_eq_rpow] at hlr
    have hsplit : Real.log t ^ (A + 1) = Real.log t ^ A * Real.log t :=
      Real.rpow_add_one hℓ.ne' A
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hsq0 := Real.sqrt_nonneg (t : ℝ)
    have h := mul_le_mul_of_nonneg_left hlr (mul_nonneg (mul_nonneg zero_le_two hk0) hsq0)
    rw [hsplit] at h
    have he : 2 * (k : ℝ) * Real.sqrt t * ((2 * (A + 1)) ^ (A + 1) * Real.sqrt t) =
        2 * k * (2 * (A + 1)) ^ (A + 1) * t := by
      calc 2 * (k : ℝ) * Real.sqrt t * ((2 * (A + 1)) ^ (A + 1) * Real.sqrt t)
          = 2 * k * (2 * (A + 1)) ^ (A + 1) * (Real.sqrt t * Real.sqrt t) := by ring
        _ = 2 * k * (2 * (A + 1)) ^ (A + 1) * t := by rw [Real.mul_self_sqrt ht0.le]
    linarith
  rw [hprime, add_mul, add_div]
  exact (norm_add_le _ _).trans (add_le_add (hpr t (by exact_mod_cast ht)) (hnot.trans hsmall))

/-- `|S(m)| ⩽ (2^{A′}B + 1) m/(log(m+1))^{A′}` for every `m ⩾ 1`. -/
theorem psum_bound_succ (F : ℕ → ℂ) (A' B : ℝ) (hA' : 0 ≤ A') (hB : 0 ≤ B)
    (h1 : ‖psum F 1‖ ≤ 1) (h : ∀ m : ℕ, 2 ≤ m → ‖psum F m‖ ≤ B * m / Real.log m ^ A')
    (m : ℕ) (hm : 1 ≤ m) :
    ‖psum F m‖ ≤ (2 ^ A' * B + 1) * m / Real.log ((m + 1 : ℕ) : ℝ) ^ A' := by
  have hm1 : (0 : ℝ) < Real.log ((m + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < m + 1))
  have hP1 := Real.rpow_pos_of_pos hm1 A'
  have hT : (0 : ℝ) ≤ 2 ^ A' * B := mul_nonneg (Real.rpow_nonneg zero_le_two _) hB
  rw [le_div_iff₀ hP1]
  rcases Nat.lt_or_ge m 2 with (h2 | h2)
  · obtain rfl : m = 1 := by omega
    have hl : Real.log ((1 + 1 : ℕ) : ℝ) ^ A' ≤ 1 := by
      refine Real.rpow_le_one hm1.le ?_ hA'
      rw [show ((1 + 1 : ℕ) : ℝ) = 2 by norm_num]
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    calc ‖psum F 1‖ * Real.log ((1 + 1 : ℕ) : ℝ) ^ A' ≤ 1 * 1 :=
          mul_le_mul h1 hl hP1.le zero_le_one
      _ ≤ (2 ^ A' * B + 1) * ((1 : ℕ) : ℝ) := by push_cast; linarith
  · have hlm : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    have hPm := Real.rpow_pos_of_pos hlm A'
    have hm0' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hle : Real.log ((m + 1 : ℕ) : ℝ) ≤ 2 * Real.log m := by
      have hmm : ((m + 1 : ℕ) : ℝ) ≤ (m : ℝ) * m := by
        exact_mod_cast (by nlinarith : m + 1 ≤ m * m)
      have := Real.log_le_log (by positivity) hmm
      rw [Real.log_mul hm0' hm0'] at this
      linarith
    have hpow : Real.log ((m + 1 : ℕ) : ℝ) ^ A' ≤ 2 ^ A' * Real.log m ^ A' := by
      rw [← Real.mul_rpow zero_le_two hlm.le]
      exact Real.rpow_le_rpow hm1.le hle hA'
    have hb := h m h2
    rw [le_div_iff₀ hPm] at hb
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    calc ‖psum F m‖ * Real.log ((m + 1 : ℕ) : ℝ) ^ A'
        ≤ ‖psum F m‖ * (2 ^ A' * Real.log m ^ A') :=
          mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      _ = 2 ^ A' * (‖psum F m‖ * Real.log m ^ A') := by ring
      _ ≤ 2 ^ A' * (B * m) := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg zero_le_two _)
      _ ≤ (2 ^ A' * B + 1) * m := by nlinarith

theorem norm_div_le_remWeight (f : ArithmeticFunction ℂ) (r : ℕ) (hr : 1 ≤ r) :
    ‖remF f r‖ / r ≤ remWeight f r := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  rw [remWeight, div_eq_mul_inv, ← Real.rpow_neg_one]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)) (norm_nonneg _)

/-- **The tail factor**: `(1 + log N)^{k−1} (log N)^{A′} ⌊√N⌋^{−1/4} ⩽ 2·3^{k−1}(8A)^A`. -/
theorem tail_factor_le (k : ℕ) (hk : 1 ≤ k) (A : ℝ) (hA : (k : ℝ) ≤ A) (N : ℕ) (hN : 2 ≤ N) :
    (1 + Real.log N) ^ (k - 1) * Real.log N ^ aExp k A *
        ((Nat.sqrt N : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 2 * 3 ^ (k - 1) * (8 * A) ^ A := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hℓ : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hl2 : Real.log 2 ≤ Real.log N := Real.log_le_log two_pos (by exact_mod_cast hN)
  have h2l := one_le_two_mul_log_two
  have hA0 : 0 < A := lt_of_lt_of_le (by exact_mod_cast hk) hA
  have hs1 : 1 ≤ Nat.sqrt N := Nat.sqrt_pos.mpr (by omega)
  have hs0 : (0 : ℝ) < Nat.sqrt N := by exact_mod_cast hs1
  have h1 : (1 + Real.log N) ^ (k - 1) ≤ 3 ^ (k - 1) * Real.log N ^ (k - 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have h2 : Real.log N ^ (k - 1) * Real.log N ^ aExp k A = Real.log N ^ A := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hℓ]
    congr 1
    unfold aExp
    rw [Nat.cast_sub hk]
    push_cast
    ring
  have h3 := log_rpow_le N A (1 / 8) (by exact_mod_cast (by omega : 1 ≤ N)) hA0 (by norm_num)
  rw [show A / (1 / 8 : ℝ) = 8 * A by ring] at h3
  have h4 : (N : ℝ) ^ (1 / 8 : ℝ) ≤ 2 * ((Nat.sqrt N : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
    have hlt : Real.sqrt N ≤ 2 * (Nat.sqrt N : ℝ) := by
      have := Real.real_sqrt_lt_nat_sqrt_succ (a := N)
      have : (1 : ℝ) ≤ Nat.sqrt N := by exact_mod_cast hs1
      linarith
    have he : (N : ℝ) ^ (1 / 8 : ℝ) = Real.sqrt N ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]
      norm_num
    rw [he]
    calc Real.sqrt N ^ (1 / 4 : ℝ) ≤ (2 * (Nat.sqrt N : ℝ)) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (Real.sqrt_nonneg _) hlt (by norm_num)
      _ = 2 ^ (1 / 4 : ℝ) * (Nat.sqrt N : ℝ) ^ (1 / 4 : ℝ) := Real.mul_rpow zero_le_two hs0.le
      _ ≤ 2 * (Nat.sqrt N : ℝ) ^ (1 / 4 : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hs0.le _)
          calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
  have hinv : ((Nat.sqrt N : ℕ) : ℝ) ^ (1 / 4 : ℝ) * ((Nat.sqrt N : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) = 1 := by
    rw [← Real.rpow_add hs0]
    norm_num
  have hpos := Real.rpow_pos_of_pos hs0 (-(1 / 4 : ℝ))
  have hPa := Real.rpow_pos_of_pos hℓ (aExp k A)
  have h8A : 0 ≤ (8 * A) ^ A := Real.rpow_nonneg (by linarith) _
  have h3k : (0 : ℝ) ≤ 3 ^ (k - 1) := by positivity
  calc (1 + Real.log N) ^ (k - 1) * Real.log N ^ aExp k A * ((Nat.sqrt N : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))
      ≤ (3 ^ (k - 1) * Real.log N ^ (k - 1)) * Real.log N ^ aExp k A *
          ((Nat.sqrt N : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hPa.le) hpos.le
    _ = 3 ^ (k - 1) * Real.log N ^ A * ((Nat.sqrt N : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [← h2]
        ring
    _ ≤ 3 ^ (k - 1) * ((8 * A) ^ A * (2 * ((Nat.sqrt N : ℕ) : ℝ) ^ (1 / 4 : ℝ))) *
          ((Nat.sqrt N : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ h3k) hpos.le
        exact h3.trans (mul_le_mul_of_nonneg_left h4 h8A)
    _ = 2 * 3 ^ (k - 1) * (8 * A) ^ A *
          (((Nat.sqrt N : ℕ) : ℝ) ^ (1 / 4 : ℝ) * ((Nat.sqrt N : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) := by
        ring
    _ = 2 * 3 ^ (k - 1) * (8 * A) ^ A := by rw [hinv, mul_one]

/-- **From `τ_f` back to `f`**, through `f = τ_f ∗ r_f` split at `r ⩽ √N`. Linear in `B`. -/
theorem transfer_bound (k : ℕ) (hk : 1 ≤ k) (A : ℝ) (hA : (k : ℝ) ≤ A) (W : ℝ) (hW0 : 0 ≤ W) :
    ∃ d₁ d₂ : ℝ, 0 ≤ d₁ ∧ 0 ≤ d₂ ∧ ∀ (f : ArithmeticFunction ℂ) (B : ℝ), 0 ≤ B →
      (∀ n, ‖f n‖ ≤ tauK k n) → (∀ N, ∑ n ∈ Ioc 0 N, remWeight f n ≤ W) →
      (∀ m : ℕ, 2 ≤ m → ‖psum (tauF f) m‖ ≤ B * m / Real.log m ^ aExp k A) →
      ∀ N : ℕ, 2 ≤ N → ‖∑ n ∈ Ioc 0 N, f n‖ ≤ (d₁ * B + d₂) * N / Real.log N ^ aExp k A := by
  have ha := aExp_ge_one k A hA
  have hA0 : 0 < A := lt_of_lt_of_le (by exact_mod_cast hk) hA
  have hT : (0 : ℝ) < 2 ^ aExp k A := by positivity
  have hct : (0 : ℝ) ≤ 2 * 3 ^ (k - 1) * (8 * A) ^ A :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)
  refine ⟨2 ^ aExp k A * 2 ^ aExp k A * W,
    2 ^ aExp k A * W + 2 * 3 ^ (k - 1) * (8 * A) ^ A * W, by positivity, by positivity, ?_⟩
  intro f B hB hfk hW hS N hN
  have hfp : ∀ p, p.Prime → ‖f p‖ ≤ k := fun p hp => (hfk p).trans (le_of_eq (tauK_prime k hp))
  have hF : ∀ n, ‖tauF f n‖ ≤ tauK k n := norm_tauF_le f k hfp
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hℓ : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hPa := Real.rpow_pos_of_pos hℓ (aExp k A)
  have hs1 : 1 ≤ Nat.sqrt N := Nat.sqrt_pos.mpr (by omega)
  have hsN : Nat.sqrt N ≤ N := Nat.sqrt_le_self N
  have hdec : ∑ n ∈ Ioc 0 N, f n = ∑ r ∈ Ioc 0 N, remF f r * psum (tauF f) (N / r) := by
    have h := sum_Ioc_mul_eq_sum_sum (remF f) (tauF f) N
    rw [mul_comm (remF f) (tauF f), tauF_mul_remF] at h
    exact h
  rw [hdec, ← sum_Ioc_consecutive _ (Nat.zero_le _) hsN, le_div_iff₀ hPa, add_mul]
  -- small r
  have hsmall : ‖∑ r ∈ Ioc 0 (Nat.sqrt N), remF f r * psum (tauF f) (N / r)‖ *
      Real.log N ^ aExp k A ≤ (2 ^ aExp k A * B + 1) * 2 ^ aExp k A * N * W := by
    have hterm : ∀ r ∈ Ioc 0 (Nat.sqrt N), ‖remF f r * psum (tauF f) (N / r)‖ *
        Real.log N ^ aExp k A ≤ (2 ^ aExp k A * B + 1) * 2 ^ aExp k A * N * remWeight f r := by
      intro r hr
      obtain ⟨hr0, hrs⟩ := mem_Ioc.mp hr
      have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
      have hNr1 : 1 ≤ N / r := (Nat.le_div_iff_mul_le hr0).mpr (by omega)
      have hb := psum_bound_succ (tauF f) (aExp k A) B (by linarith) hB
        (norm_psum_one_le hF) hS (N / r) hNr1
      have hrs' : (r : ℝ) ≤ Real.sqrt N :=
        (by exact_mod_cast hrs : (r : ℝ) ≤ Nat.sqrt N).trans Real.nat_sqrt_le_real_sqrt
      have hsqpos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
      have hge : Real.sqrt N ≤ ((N / r + 1 : ℕ) : ℝ) := by
        have h1 : Real.sqrt N ≤ (N : ℝ) / r := by
          rw [le_div_iff₀ hr0']
          calc Real.sqrt N * r ≤ Real.sqrt N * Real.sqrt N :=
                mul_le_mul_of_nonneg_left hrs' hsqpos.le
            _ = N := Real.mul_self_sqrt hNpos.le
        have h2 := Nat.lt_div_mul_add (a := N) hr0
        have h3 : (N : ℝ) / r < ((N / r : ℕ) : ℝ) + 1 := by
          rw [div_lt_iff₀ hr0']
          have : (N : ℝ) < ((N / r : ℕ) : ℝ) * r + r := by exact_mod_cast h2
          linarith
        push_cast
        linarith
      have hlog : Real.log N / 2 ≤ Real.log ((N / r + 1 : ℕ) : ℝ) := by
        rw [← Real.log_sqrt hNpos.le]
        exact Real.log_le_log hsqpos hge
      have hl2 : 0 < Real.log N / 2 := by linarith
      have hLL : 0 < Real.log ((N / r + 1 : ℕ) : ℝ) := hl2.trans_le hlog
      have hLLa := Real.rpow_pos_of_pos hLL (aExp k A)
      have hden : Real.log N ^ aExp k A ≤
          2 ^ aExp k A * Real.log ((N / r + 1 : ℕ) : ℝ) ^ aExp k A := by
        have := Real.rpow_le_rpow hl2.le hlog (by linarith : 0 ≤ aExp k A)
        rw [Real.div_rpow hℓ.le zero_le_two, div_le_iff₀ hT] at this
        linarith
      have hSP : ‖psum (tauF f) (N / r)‖ * Real.log N ^ aExp k A ≤
          (2 ^ aExp k A * B + 1) * ((N / r : ℕ) : ℝ) * 2 ^ aExp k A := by
        calc ‖psum (tauF f) (N / r)‖ * Real.log N ^ aExp k A
            ≤ ((2 ^ aExp k A * B + 1) * ((N / r : ℕ) : ℝ) /
                Real.log ((N / r + 1 : ℕ) : ℝ) ^ aExp k A) *
              (2 ^ aExp k A * Real.log ((N / r + 1 : ℕ) : ℝ) ^ aExp k A) :=
              mul_le_mul hb hden hPa.le (div_nonneg (by positivity) hLLa.le)
          _ = (2 ^ aExp k A * B + 1) * ((N / r : ℕ) : ℝ) * 2 ^ aExp k A := by
              field_simp
      have hcast : ((N / r : ℕ) : ℝ) ≤ (N : ℝ) / r := Nat.cast_div_le
      have hw := norm_div_le_remWeight f r hr0
      have hc0 : 0 ≤ (2 ^ aExp k A * B + 1) * 2 ^ aExp k A := by positivity
      calc ‖remF f r * psum (tauF f) (N / r)‖ * Real.log N ^ aExp k A
          = ‖remF f r‖ * (‖psum (tauF f) (N / r)‖ * Real.log N ^ aExp k A) := by
            rw [norm_mul, mul_assoc]
        _ ≤ ‖remF f r‖ * ((2 ^ aExp k A * B + 1) * ((N / r : ℕ) : ℝ) * 2 ^ aExp k A) :=
            mul_le_mul_of_nonneg_left hSP (norm_nonneg _)
        _ ≤ ‖remF f r‖ * ((2 ^ aExp k A * B + 1) * ((N : ℝ) / r) * 2 ^ aExp k A) := by
            gcongr
        _ = (2 ^ aExp k A * B + 1) * 2 ^ aExp k A * N * (‖remF f r‖ / r) := by ring
        _ ≤ (2 ^ aExp k A * B + 1) * 2 ^ aExp k A * N * remWeight f r :=
            mul_le_mul_of_nonneg_left hw (mul_nonneg hc0 hNpos.le)
    have hsumW : ∑ r ∈ Ioc 0 (Nat.sqrt N), remWeight f r ≤ W := hW _
    calc ‖∑ r ∈ Ioc 0 (Nat.sqrt N), remF f r * psum (tauF f) (N / r)‖ * Real.log N ^ aExp k A
        ≤ (∑ r ∈ Ioc 0 (Nat.sqrt N), ‖remF f r * psum (tauF f) (N / r)‖) *
            Real.log N ^ aExp k A :=
          mul_le_mul_of_nonneg_right (norm_sum_le _ _) hPa.le
      _ = ∑ r ∈ Ioc 0 (Nat.sqrt N), ‖remF f r * psum (tauF f) (N / r)‖ *
            Real.log N ^ aExp k A := by rw [sum_mul]
      _ ≤ ∑ r ∈ Ioc 0 (Nat.sqrt N),
            (2 ^ aExp k A * B + 1) * 2 ^ aExp k A * N * remWeight f r := sum_le_sum hterm
      _ = (2 ^ aExp k A * B + 1) * 2 ^ aExp k A * N *
            ∑ r ∈ Ioc 0 (Nat.sqrt N), remWeight f r := by rw [mul_sum]
      _ ≤ (2 ^ aExp k A * B + 1) * 2 ^ aExp k A * N * W :=
          mul_le_mul_of_nonneg_left hsumW (by positivity)
  -- large r
  have hlarge : ‖∑ r ∈ Ioc (Nat.sqrt N) N, remF f r * psum (tauF f) (N / r)‖ *
      Real.log N ^ aExp k A ≤ 2 * 3 ^ (k - 1) * (8 * A) ^ A * W * N := by
    have hterm : ∀ r ∈ Ioc (Nat.sqrt N) N, ‖remF f r * psum (tauF f) (N / r)‖ ≤
        N * (1 + Real.log N) ^ (k - 1) * (‖remF f r‖ / r) := by
      intro r hr
      have hr0 : 0 < r := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hr).1
      have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
      rw [norm_mul]
      have ht := norm_psum_le_trivial hF hk (N / r)
      have hl0 := Real.log_natCast_nonneg (N / r)
      have h1 : ((N / r : ℕ) : ℝ) * (1 + Real.log ((N / r : ℕ) : ℝ)) ^ (k - 1) ≤
          ((N : ℝ) / r) * (1 + Real.log N) ^ (k - 1) :=
        mul_le_mul Nat.cast_div_le
          (pow_le_pow_left₀ (by linarith) (by linarith [log_natDiv_le N r]) _)
          (pow_nonneg (by linarith) _) (by positivity)
      calc ‖remF f r‖ * ‖psum (tauF f) (N / r)‖
          ≤ ‖remF f r‖ * (((N : ℝ) / r) * (1 + Real.log N) ^ (k - 1)) :=
            mul_le_mul_of_nonneg_left (ht.trans h1) (norm_nonneg _)
        _ = N * (1 + Real.log N) ^ (k - 1) * (‖remF f r‖ / r) := by ring
    have hsum := rem_sum_div_le f W hW (Nat.sqrt N) N hs1
    have hfac := tail_factor_le k hk A hA N hN
    have hc0 : 0 ≤ (N : ℝ) * (1 + Real.log N) ^ (k - 1) * Real.log N ^ aExp k A :=
      mul_nonneg (mul_nonneg hNpos.le (pow_nonneg (by linarith) _)) hPa.le
    calc ‖∑ r ∈ Ioc (Nat.sqrt N) N, remF f r * psum (tauF f) (N / r)‖ * Real.log N ^ aExp k A
        ≤ (∑ r ∈ Ioc (Nat.sqrt N) N, N * (1 + Real.log N) ^ (k - 1) * (‖remF f r‖ / r)) *
            Real.log N ^ aExp k A :=
          mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans (sum_le_sum hterm)) hPa.le
      _ = (N * (1 + Real.log N) ^ (k - 1) * Real.log N ^ aExp k A) *
            ∑ r ∈ Ioc (Nat.sqrt N) N, ‖remF f r‖ / r := by
          rw [← mul_sum]
          ring
      _ ≤ (N * (1 + Real.log N) ^ (k - 1) * Real.log N ^ aExp k A) *
            (W * ((Nat.sqrt N : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum hc0
      _ = N * W * ((1 + Real.log N) ^ (k - 1) * Real.log N ^ aExp k A *
            ((Nat.sqrt N : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) := by ring
      _ ≤ N * W * (2 * 3 ^ (k - 1) * (8 * A) ^ A) :=
          mul_le_mul_of_nonneg_left hfac (mul_nonneg hNpos.le hW0)
      _ = 2 * 3 ^ (k - 1) * (8 * A) ^ A * W * N := by ring
  have hX := (norm_add_le _ _).trans (le_refl (‖∑ r ∈ Ioc 0 (Nat.sqrt N),
    remF f r * psum (tauF f) (N / r)‖ + ‖∑ r ∈ Ioc (Nat.sqrt N) N,
    remF f r * psum (tauF f) (N / r)‖))
  have hX' := mul_le_mul_of_nonneg_right hX hPa.le
  rw [add_mul] at hX'
  nlinarith

/-- **Exercise 14.8 with the constant linear in `M`** (book p. 155), for every `k ⩾ 1` and
`A ⩾ k`: if `f` is multiplicative, `|f| ⩽ τ_k`, and `|Σ_{p⩽x} f(p) log p| ⩽ Mx/(log x)^A` for
`x ⩾ 2`, then `|Σ_{n⩽x} f(n)| ⩽ (c₁M + c₂) x/(log x)^{A−k+1}` for every natural `x ⩾ 2`, with
`c₁`, `c₂` depending only on `k` and `A`. Unconditional and elementary. -/
theorem exercise14_8_linear_of_le (k : ℕ) (hk : 1 ≤ k) (A : ℝ) (hA : (k : ℝ) ≤ A) :
    ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧
      ∀ (f : ArithmeticFunction ℂ) (M : ℝ), f.IsMultiplicative → 0 ≤ M →
        (∀ n, ‖f n‖ ≤ (tauK k n : ℝ)) →
        (∀ x : ℝ, 2 ≤ x →
          ‖∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, f p * (Real.log p : ℂ)‖ ≤
            M * x / Real.log x ^ A) →
        ∀ x : ℕ, 2 ≤ x →
          ‖∑ n ∈ Finset.Icc 1 x, f n‖ ≤ (c₁ * M + c₂) * x / Real.log x ^ (A - k + 1) := by
  have hA0 : 0 < A := lt_of_lt_of_le (by exact_mod_cast hk) hA
  obtain ⟨W, hW0, hW⟩ := remWeight_sum_le k
  obtain ⟨cP, hcP, hPb⟩ := lamTau_partial_sum_le k A hA0
  obtain ⟨c₁, c₂, hc₁, hc₂, hτ⟩ := tau_sum_bound k hk A hA
  obtain ⟨d₁, d₂, hd₁, hd₂, htr⟩ := transfer_bound k hk A hA W hW0
  refine ⟨d₁ * c₁, d₁ * (c₁ * cP + c₂) + d₂, mul_nonneg hd₁ hc₁, by positivity, ?_⟩
  intro f M hf hM hfk hpr x hx
  have hfp : ∀ p, p.Prime → ‖f p‖ ≤ k := fun p hp => (hfk p).trans (le_of_eq (tauK_prime k hp))
  have hF : ∀ n, ‖tauF f n‖ ≤ tauK k n := norm_tauF_le f k hfp
  have hG : ∀ n, ‖lamTau f n‖ ≤ k * Λ n := norm_lamTau_le f k hfp
  have hlog : ∀ N, ∑ n ∈ Ioc 0 N, tauF f n * (Real.log n : ℂ) =
      ∑ a ∈ Ioc 0 N, lamTau f a * psum (tauF f) (N / a) := by
    intro N
    rw [sum_mul_log_eq (tauF f) (tauF_isMultiplicative f).map_one N]
    exact sum_congr rfl fun a ha => by rw [lamF_tauF_eq f (mem_Ioc.mp ha).1]
  have hS := hτ (tauF f) (lamTau f) (M + cP) (by linarith) hF hG hlog (hPb f M hfp hpr)
  have h := htr f (c₁ * (M + cP) + c₂) (by positivity) hfk (hW f hf hfk) hS x hx
  rw [← Ioc_zero_eq_Icc]
  refine h.trans (le_of_eq ?_)
  unfold aExp
  ring

/-- **Exercise 14.8 in the shape of the brief**: `k ∈ {1, 2}`. -/
theorem exercise14_8_linear (k : ℕ) (hk : k = 1 ∨ k = 2) (A : ℝ) (hA : (k : ℝ) ≤ A) :
    ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧
      ∀ (f : ArithmeticFunction ℂ) (M : ℝ), f.IsMultiplicative → 0 ≤ M →
        (∀ n, ‖f n‖ ≤ (tauK k n : ℝ)) →
        (∀ x : ℝ, 2 ≤ x →
          ‖∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, f p * (Real.log p : ℂ)‖ ≤
            M * x / Real.log x ^ A) →
        ∀ x : ℕ, 2 ≤ x →
          ‖∑ n ∈ Finset.Icc 1 x, f n‖ ≤ (c₁ * M + c₂) * x / Real.log x ^ (A - k + 1) :=
  exercise14_8_linear_of_le k (by rcases hk with rfl | rfl <;> norm_num) A hA

end Endpoint


section KappaZero

/-! ## The case `κ = 0` of `theorem13_2_obligation`

`theorem13_2_obligation` (Brief 67, frozen) quantifies over `κ` with the side condition
`κ = 0 ∨ κ = −1`. `theorem13_2_case κ` is its body at one value of `κ`, and
`theorem13_2_obligation_iff` shows the obligation is exactly the conjunction of the two
cases. `theorem13_2_kappa_zero` proves the case `κ = 0` with no hypothesis; the obligation
itself stays open until the case `κ = −1` is proved. -/

/-- The body of `theorem13_2_obligation` at a fixed `κ`. -/
def theorem13_2_case (κ : ℤ) : Prop :=
  ∀ (ε : ℝ) (J : ℕ) (C : ℝ → ℝ), 0 < ε → 1 ≤ J →
    ∃ K : ℝ, ∀ (f : ArithmeticFunction ℂ) (Q : ℝ), f.IsMultiplicative → 2 ≤ Q →
      (∀ n : ℕ, ‖f n‖ ≤ 1) →
      (∀ A : ℝ, 0 < A → ∀ x : ℝ, Q ≤ x →
        ‖∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, f p * (Real.log p : ℂ) -
            (κ : ℂ) * (x : ℂ)‖ ≤ C A * x / Real.log x ^ A) →
      ∀ x : ℕ, Real.exp (Real.log Q ^ (1 + ε)) ≤ x →
        ‖∑ n ∈ Finset.Icc 1 x, f n‖ ≤
          K * x * Real.log Q ^ (J + 1) / Real.log x ^ ((J : ℝ) + 1 - κ)

/-- **The instance lemma**: the frozen obligation is exactly its two cases `κ = 0` and
`κ = −1`. -/
theorem theorem13_2_obligation_iff :
    MoebiusProgressions.theorem13_2_obligation ↔
      theorem13_2_case 0 ∧ theorem13_2_case (-1) := by
  unfold MoebiusProgressions.theorem13_2_obligation theorem13_2_case
  constructor
  · intro h
    exact ⟨fun ε J C hε hJ => h ε J 0 C hε hJ (Or.inl rfl),
      fun ε J C hε hJ => h ε J (-1) C hε hJ (Or.inr rfl)⟩
  · rintro ⟨h0, h1⟩ ε J κ C hε hJ hκ
    rcases hκ with rfl | rfl
    · exact h0 ε J C hε hJ
    · exact h1 ε J C hε hJ

/-- The prime sum below `Q`: `|Σ_{p⩽x} f(p) log p| ⩽ θ(x) ⩽ (log 4) x` when `|f| ⩽ 1`. -/
theorem norm_prime_sum_le_log4 (f : ArithmeticFunction ℂ) (hf1 : ∀ n : ℕ, ‖f n‖ ≤ 1)
    (x : ℝ) (hx : 0 ≤ x) :
    ‖∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, f p * (Real.log p : ℂ)‖ ≤ Real.log 4 * x := by
  have hset : (Icc 1 ⌊x⌋₊).filter Nat.Prime = (Icc 0 ⌊x⌋₊).filter Nat.Prime := by
    ext p
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨-, h⟩, hp⟩
      exact ⟨⟨Nat.zero_le _, h⟩, hp⟩
    · rintro ⟨⟨-, h⟩, hp⟩
      exact ⟨⟨hp.one_lt.le, h⟩, hp⟩
  refine (norm_sum_le _ _).trans ?_
  calc ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, ‖f p * (Real.log p : ℂ)‖
      ≤ ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log p := by
        refine sum_le_sum fun p _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_natCast_nonneg p)]
        exact mul_le_of_le_one_left (Real.log_natCast_nonneg p) (hf1 p)
    _ = Chebyshev.theta x := by rw [Chebyshev.theta_eq_sum_Icc, hset]
    _ ≤ Real.log 4 * x := Chebyshev.theta_le_log4_mul_x hx

/-- **The case `κ = 0` of Theorem 13.2** (Koukoulopoulos, GSM 203, Theorem 13.2 at `k = 1`,
`κ = 0`), proved with no hypothesis. This is the body of `theorem13_2_obligation` with `κ`
instantiated to `0`; `theorem13_2_case_zero` restates it as `theorem13_2_case 0`.

The proof: below `Q` the prime sum is at most `θ(x) ⩽ (log 4)x`, so Exercise 14.8 (`k = 1`,
`A = J + 1`) applies with `M = |C(J+1)| + (log 4)(log Q)^{J+1}`; its constant is linear in
`M`, and `(log Q)^{J+1} ⩾ (log 2)^{J+1}` absorbs the part not proportional to
`(log Q)^{J+1}`. `K` depends only on `J` and `C`. The conclusion holds for every `x ⩾ 2`,
which covers the obligation's range `x ⩾ exp((log Q)^{1+ε})`.

Unconditional and elementary. It says nothing about the distribution of primes: its
hypothesis is that the prime sum is small. `theorem13_2_obligation` stays open; its case
`κ = −1` is not proved here. -/
theorem theorem13_2_kappa_zero :
    ∀ (ε : ℝ) (J : ℕ) (C : ℝ → ℝ), 0 < ε → 1 ≤ J →
      ∃ K : ℝ, ∀ (f : ArithmeticFunction ℂ) (Q : ℝ), f.IsMultiplicative → 2 ≤ Q →
        (∀ n : ℕ, ‖f n‖ ≤ 1) →
        (∀ A : ℝ, 0 < A → ∀ x : ℝ, Q ≤ x →
          ‖∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, f p * (Real.log p : ℂ) -
              ((0 : ℤ) : ℂ) * (x : ℂ)‖ ≤ C A * x / Real.log x ^ A) →
        ∀ x : ℕ, Real.exp (Real.log Q ^ (1 + ε)) ≤ x →
          ‖∑ n ∈ Finset.Icc 1 x, f n‖ ≤
            K * x * Real.log Q ^ (J + 1) / Real.log x ^ ((J : ℝ) + 1 - ((0 : ℤ) : ℝ)) := by
  intro ε J C hε hJ
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  obtain ⟨c₁, c₂, hc₁, hc₂, hex⟩ :=
    exercise14_8_linear 1 (Or.inl rfl) ((J : ℝ) + 1) (by push_cast; linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl₀ : 0 < Real.log 2 ^ (J + 1) := pow_pos hl2 _
  refine ⟨c₁ * Real.log 4 + (c₁ * |C ((J : ℝ) + 1)| + c₂) / Real.log 2 ^ (J + 1), ?_⟩
  intro f Q hf hQ hf1 hpr x hx
  have hlQ2 : Real.log 2 ≤ Real.log Q := Real.log_le_log two_pos hQ
  have hlQ : 0 < Real.log Q := hl2.trans_le hlQ2
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hLA : Real.log Q ^ ((J : ℝ) + 1) = Real.log Q ^ (J + 1) := by
    exact_mod_cast Real.rpow_natCast (Real.log Q) (J + 1)
  -- the size of the prime sum for every x ≥ 2
  have hM : 0 ≤ |C ((J : ℝ) + 1)| + Real.log 4 * Real.log Q ^ ((J : ℝ) + 1) :=
    add_nonneg (abs_nonneg _) (mul_nonneg hlog4 (Real.rpow_nonneg hlQ.le _))
  have hτ : ∀ n, ‖f n‖ ≤ (tauK 1 n : ℝ) := by
    intro n
    rcases Nat.eq_zero_or_pos n with (rfl | hn)
    · rw [ArithmeticFunction.map_zero, norm_zero]
      exact tauK_nonneg 1 0
    · rw [tauK_one_apply hn.ne']
      exact hf1 n
  have hprime : ∀ y : ℝ, 2 ≤ y →
      ‖∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, f p * (Real.log p : ℂ)‖ ≤
        (|C ((J : ℝ) + 1)| + Real.log 4 * Real.log Q ^ ((J : ℝ) + 1)) * y /
          Real.log y ^ ((J : ℝ) + 1) := by
    intro y hy
    have hly : 0 < Real.log y := Real.log_pos (by linarith)
    have hPy := Real.rpow_pos_of_pos hly ((J : ℝ) + 1)
    by_cases hyQ : Q ≤ y
    · have h := hpr ((J : ℝ) + 1) (by linarith) y hyQ
      rw [Int.cast_zero, zero_mul, sub_zero] at h
      refine h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by linarith))
        hPy.le)
      have := le_abs_self (C ((J : ℝ) + 1))
      have := mul_nonneg hlog4 (Real.rpow_nonneg hlQ.le ((J : ℝ) + 1))
      linarith
    · rw [not_le] at hyQ
      rw [le_div_iff₀ hPy]
      have hθ := norm_prime_sum_le_log4 f hf1 y (by linarith)
      have hyy : Real.log y ^ ((J : ℝ) + 1) ≤ Real.log Q ^ ((J : ℝ) + 1) :=
        Real.rpow_le_rpow hly.le (Real.log_le_log (by linarith) hyQ.le) (by linarith)
      have hy0 : 0 ≤ y := by linarith
      calc ‖∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, f p * (Real.log p : ℂ)‖ *
            Real.log y ^ ((J : ℝ) + 1)
          ≤ (Real.log 4 * y) * Real.log Q ^ ((J : ℝ) + 1) :=
            mul_le_mul hθ hyy hPy.le (mul_nonneg hlog4 hy0)
        _ ≤ (|C ((J : ℝ) + 1)| + Real.log 4 * Real.log Q ^ ((J : ℝ) + 1)) * y := by
            have := mul_nonneg (abs_nonneg (C ((J : ℝ) + 1))) hy0
            nlinarith
  -- x ≥ 2
  have hx2 : 2 ≤ x := by
    have hpos : 0 < Real.log Q ^ (1 + ε) := Real.rpow_pos_of_pos hlQ _
    have h1 : (1 : ℝ) < x := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr hpos) hx
    have : 1 < x := by exact_mod_cast h1
    omega
  have h := hex f _ hf hM hτ hprime x hx2
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hlx : 0 < Real.log x := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  rw [show ((J : ℝ) + 1 - ((1 : ℕ) : ℝ) + 1) = (J : ℝ) + 1 by push_cast; ring] at h
  rw [show ((J : ℝ) + 1 - ((0 : ℤ) : ℝ)) = (J : ℝ) + 1 by push_cast; ring]
  have hPx := Real.rpow_pos_of_pos hlx ((J : ℝ) + 1)
  refine h.trans ?_
  rw [div_le_div_iff_of_pos_right hPx]
  have hLp : Real.log 2 ^ (J + 1) ≤ Real.log Q ^ (J + 1) := pow_le_pow_left₀ hl2.le hlQ2 _
  have hX0 : 0 ≤ c₁ * |C ((J : ℝ) + 1)| + c₂ := add_nonneg (mul_nonneg hc₁ (abs_nonneg _)) hc₂
  have habs : c₁ * |C ((J : ℝ) + 1)| + c₂ ≤
      (c₁ * |C ((J : ℝ) + 1)| + c₂) / Real.log 2 ^ (J + 1) * Real.log Q ^ (J + 1) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl₀]
    exact mul_le_mul_of_nonneg_left hLp hX0
  have hK : c₁ * (|C ((J : ℝ) + 1)| + Real.log 4 * Real.log Q ^ ((J : ℝ) + 1)) + c₂ ≤
      (c₁ * Real.log 4 + (c₁ * |C ((J : ℝ) + 1)| + c₂) / Real.log 2 ^ (J + 1)) *
        Real.log Q ^ (J + 1) := by
    rw [hLA]
    nlinarith
  have := mul_le_mul_of_nonneg_right hK hx0
  nlinarith

/-- `theorem13_2_kappa_zero` is `theorem13_2_case 0`: the two statements are the same term. -/
theorem theorem13_2_case_zero : theorem13_2_case 0 := theorem13_2_kappa_zero

end KappaZero

end MeanValueElementary

end

end PsiQ2
