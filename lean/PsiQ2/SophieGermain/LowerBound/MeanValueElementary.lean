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

end MeanValueElementary

end

end PsiQ2
