import PsiQ2.SophieGermain.LowerBound.TypeIIBridge

/-!
# Vaughan's identity and the dyadic decomposition of `Λ♭` (Brief 63)

This module machine-checks Vaughan's identity — Lemma 23.1 of Koukoulopoulos
(GSM 203, book page 237), extracted verbatim in `docs/sg_character_large_sieve.md`
§19.1 — as exact algebra of arithmetic functions, together with the
coprimality factorization and the dyadic decomposition of `Λ♭` that feed the
type-II engine (`typeIICharacterSumCorrected_holds`, Brief 62).

**Honesty frame, unchanged.** Vaughan's identity is an exact algebraic
identity of finite divisor sums. It is not a prime-distribution result, and
nothing about the distribution of primes follows from it. The Brun survivor
lower bound remains the project's only unconditional lower-bound result.

## The source arrangement (§19.1)

Lemma 23.1, equation (23.9), for any `U, V ≥ 1` — an identity of arithmetic
functions with no constraint on `n`:

```
Λ = μ≤V ∗ log − (Λ≤U ∗ μ≤V) ∗ 1 + (Λ>U ∗ 1) ∗ μ>V + Λ≤U
```

with the book's piece names `Λ♯ := μ≤V ∗ log − (Λ≤U ∗ μ≤V) ∗ 1` (the
"structured" part, (23.10)) and `Λ♭ := (Λ>U ∗ 1) ∗ μ>V` ((23.11)) — the
latter exactly the project's frozen `lambdaFlat`. The truncation conventions
are (23.6): `f≤V(n) := 1_{n≤V}·f(n)`, `f>V(n) := 1_{n>V}·f(n)` — non-strict
at the `≤` side, matching the frozen `truncMangoldtAbove`/`truncMoebiusAbove`
and the companion `Below` truncations of this module.

## Design decisions

- **Plain `ℕ → ℂ` sequences throughout**, per the project convention recorded
  in `KFrameInterface.lean`'s header: the endpoints are never stated in
  mathlib's `ArithmeticFunction` ring. That ring is used only *inside proofs*,
  through the bridge `seqToAF`/`dirichletConvC_eq_af_mul` of the convolution-
  algebra section — exactly the transfer route the brief sanctions.
- **`KFrameInterface.lean` is reused, never edited**: `truncMangoldtAbove`,
  `truncMoebiusAbove`, `oneConvTruncMangoldtAbove`, `lambdaFlat` are the
  frozen definitions consumed as they are.
- **`lambdaSharp` is the complement** `Λ − Λ♭` — the object the type-I brief
  consumes. The book's `Λ♯` is only the two type-I pieces; the complement is
  `Λ♯ + Λ≤U`, three short pieces. The convention difference is recorded in
  §19.1 and in the definition's docstring.
-/

namespace PsiQ2

open Finset Real Complex
open scoped NNReal

noncomputable section

namespace Vaughan

/-- **The truncated von Mangoldt function below `U`** — `Λ_{≤U}(n)` of the
sources, the complement of the frozen `truncMangoldtAbove`: `Λ(n)` for
`n ≤ U`, zero else. Same real-threshold style as the frozen truncation. -/
def truncMangoldtBelow (U : ℝ) (n : ℕ) : ℂ :=
  if (n : ℝ) ≤ U then (ArithmeticFunction.vonMangoldt n : ℂ) else 0

/-- **The truncated Möbius function below `V`** — `μ_{≤V}(n)`, same
convention. -/
def truncMoebiusBelow (V : ℝ) (n : ℕ) : ℂ :=
  if (n : ℝ) ≤ V then (ArithmeticFunction.moebius n : ℂ) else 0

/-- **The logarithm sequence** — `log n` as a complex number. `Real.log 0 = 0`
in mathlib, so the value at `n = 0` is `0` definitionally, matching the
positive-integer support convention. -/
def logSeq (n : ℕ) : ℂ := Real.log (n : ℝ)

/-- **The constant-`1` sequence supported on positive integers** — the `1` of
the convolutions in the sources, vanishing at `0` per the arithmetic-function
convention. -/
def oneSeq (n : ℕ) : ℂ := if n = 0 then 0 else 1

/-- **The von Mangoldt sequence** — mathlib's `Λ` coerced pointwise to `ℂ`,
the plain-sequence form of the project's convention. -/
def mangoldtSeq (n : ℕ) : ℂ := ArithmeticFunction.vonMangoldt n

/-- **The Möbius sequence** — mathlib's `μ` coerced pointwise. -/
def moebiusSeq (n : ℕ) : ℂ := ArithmeticFunction.moebius n

/-- **The convolution unit** — `δ(n) = 1_{n=1}` of the sources (equation
(23.8) uses exactly this notation). -/
def deltaSeq (n : ℕ) : ℂ := if n = 1 then 1 else 0

/-- **The splitting of `Λ` at `U`** — the pointwise identity
`Λ_{≤U} + Λ_{>U} = Λ`, exact complementarity of the truncation conditions. -/
theorem truncMangoldtBelow_add_truncMangoldtAbove (U : ℝ) (n : ℕ) :
    truncMangoldtBelow U n + truncMangoldtAbove U n = mangoldtSeq n := by
  unfold truncMangoldtBelow truncMangoldtAbove mangoldtSeq
  by_cases h : (n : ℝ) ≤ U
  · rw [if_pos h, if_neg (not_lt.mpr h)]; ring
  · rw [if_neg h, if_pos (not_le.mp h)]; ring

/-- **The splitting of `μ` at `V`** — the same pointwise identity for the
Möbius truncations. -/
theorem truncMoebiusBelow_add_truncMoebiusAbove (V : ℝ) (n : ℕ) :
    truncMoebiusBelow V n + truncMoebiusAbove V n = moebiusSeq n := by
  unfold truncMoebiusBelow truncMoebiusAbove moebiusSeq
  by_cases h : (n : ℝ) ≤ V
  · rw [if_pos h, if_neg (not_lt.mpr h)]; ring
  · rw [if_neg h, if_pos (not_le.mp h)]; ring

/-- Every sequence in play vanishes at `0` — the arithmetic-function
convention of the sources, needed for the convolution bridge. mathlib's `Λ`
vanishes at `0`, so both branches of the truncation do. -/
theorem truncMangoldtBelow_zero (U : ℝ) : truncMangoldtBelow U 0 = 0 := by
  unfold truncMangoldtBelow
  split_ifs with h
  · exact_mod_cast ArithmeticFunction.map_zero (f := ArithmeticFunction.vonMangoldt)
  · rfl

theorem truncMangoldtAbove_zero (U : ℝ) : truncMangoldtAbove U 0 = 0 := by
  unfold truncMangoldtAbove
  split_ifs with h
  · exact_mod_cast ArithmeticFunction.map_zero (f := ArithmeticFunction.vonMangoldt)
  · rfl

theorem truncMoebiusBelow_zero (V : ℝ) : truncMoebiusBelow V 0 = 0 := by
  unfold truncMoebiusBelow
  split_ifs with h
  · exact_mod_cast ArithmeticFunction.map_zero (f := ArithmeticFunction.moebius)
  · rfl

theorem truncMoebiusAbove_zero (V : ℝ) : truncMoebiusAbove V 0 = 0 := by
  unfold truncMoebiusAbove
  split_ifs with h
  · exact_mod_cast ArithmeticFunction.map_zero (f := ArithmeticFunction.moebius)
  · rfl

theorem logSeq_zero : logSeq 0 = 0 := by simp [logSeq]

theorem oneSeq_zero : oneSeq 0 = 0 := if_pos rfl

theorem mangoldtSeq_zero : mangoldtSeq 0 = 0 := by
  simp [mangoldtSeq]

theorem moebiusSeq_zero : moebiusSeq 0 = 0 := by
  simp [moebiusSeq]

theorem deltaSeq_zero : deltaSeq 0 = 0 := by
  unfold deltaSeq; rw [if_neg (by norm_num : (0 : ℕ) ≠ 1)]

section ConvolutionAlgebra

/-! ## The convolution algebra for `dirichletConvC`

The brief's WS1.2, through the `ArithmeticFunction` bridge: a single
reindexing lemma equates the divisor-sum convolution with mathlib's
`divisorsAntidiagonal` convolution, after which commutativity and
associativity are evaluations of the ring identities of
`ArithmeticFunction ℂ`. Distributivity is proved directly — it is pointwise
finite-sum algebra needing no bridge. All endpoints are hypothesis-free:
values at `0` never enter a convolution at positive `n` (both divisor
indices are positive), and at `n = 0` every convolution vanishes
definitionally, so the zero-normalization used to construct the bridge is
invisible. The route taken is recorded in the module header: the
`ArithmeticFunction` bridge, as the brief anticipated. -/

/-- **The arithmetic-function realization of a sequence** — `ZeroHom.mk`
with the vanishing proof, the constructor through which mathlib's ring
structure is accessed. -/
def seqToAF (f : ℕ → ℂ) (hf : f 0 = 0) : ArithmeticFunction ℂ := ⟨f, hf⟩

/-- **The divisor reindexing** — the sum over `m ∣ n` of `F m (n/m)` equals
the sum over the divisor antidiagonal of `F x.1 x.2`. The first projection
of the antidiagonal maps it bijectively onto the divisors, each pair
determined by its first component since `x.1 * x.2 = n` fixes `x.2 = n/x.1`. -/
theorem divisors_sum_eq_antidiagonal_sum (n : ℕ) (F : ℕ → ℕ → ℂ) :
    ∑ m ∈ n.divisors, F m (n / m) = ∑ x ∈ n.divisorsAntidiagonal, F x.1 x.2 := by
  conv_lhs => rw [← Nat.image_fst_divisorsAntidiagonal]
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro x hx
    have hmem := Nat.mem_divisorsAntidiagonal.mp hx
    have h1 : x.1 ≠ 0 := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hx
    congr 1
    have hdiv : n / x.1 = x.2 := by
      rw [← hmem.1]
      exact Nat.mul_div_cancel_left x.2 (Nat.pos_of_ne_zero h1)
    exact hdiv
  · intro x hx y hy hxy
    have hxm := Nat.mem_divisorsAntidiagonal.mp hx
    have hym := Nat.mem_divisorsAntidiagonal.mp hy
    have h1 : x.1 ≠ 0 := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hx
    have e1 : x.1 * x.2 = x.1 * y.2 := by
      have e0 : x.1 * x.2 = y.1 * y.2 := hxm.1.trans hym.1.symm
      rwa [← hxy] at e0
    have h2eq : x.2 = y.2 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h1) e1
    exact Prod.ext hxy h2eq

/-- **The pointwise bridge** — for sequences vanishing at `0`, the
`dirichletConvC` evaluation is the `ArithmeticFunction` multiplication
evaluation. -/
theorem dirichletConvC_eq_af_mul (f g : ℕ → ℂ) (hf : f 0 = 0) (hg : g 0 = 0)
    (n : ℕ) :
    dirichletConvC f g n = (seqToAF f hf * seqToAF g hg) n := by
  rw [ArithmeticFunction.mul_apply]
  exact divisors_sum_eq_antidiagonal_sum n (fun a b => f a * g b)

/-- Every convolution vanishes at `0` — the divisor set is empty. -/
theorem dirichletConvC_apply_zero (f g : ℕ → ℂ) : dirichletConvC f g 0 = 0 := by
  unfold dirichletConvC
  rw [Nat.divisors_zero, Finset.sum_empty]

/-- **Zero normalization** — the sequence forced to vanish at `0`, agreeing
with the original everywhere else. -/
def zeroNorm (f : ℕ → ℂ) : ℕ → ℂ := fun n => if n = 0 then 0 else f n

theorem zeroNorm_zero (f : ℕ → ℂ) : zeroNorm f 0 = 0 := if_pos rfl

theorem zeroNorm_apply_of_ne_zero (f : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0) :
    zeroNorm f n = f n := if_neg hn

/-- **The canonical arithmetic function of a sequence** — the zero-normalized
realization, defined for every sequence with no hypotheses. -/
def afOf (f : ℕ → ℂ) : ArithmeticFunction ℂ := seqToAF (zeroNorm f) (zeroNorm_zero f)

/-- The evaluation of the canonical realization is the zero-normalized
sequence — definitionally, exposed for rewriting. -/
theorem afOf_apply (f : ℕ → ℂ) (n : ℕ) : (afOf f) n = zeroNorm f n := rfl

/-- **Normalization invisibility at positive `n`** — a convolution never
evaluates its arguments at `0` (both divisor indices of a positive integer
are positive), so zero-normalizing them changes nothing. -/
theorem dirichletConvC_eq_zeroNorm (f g : ℕ → ℂ) {n : ℕ} (hn : 1 ≤ n) :
    dirichletConvC f g n = dirichletConvC (zeroNorm f) (zeroNorm g) n := by
  unfold dirichletConvC
  apply Finset.sum_congr rfl
  intro m hm
  have hmpos : m ≠ 0 := ne_of_gt (Nat.pos_of_mem_divisors hm)
  have hnmp : n / m ≠ 0 := by
    have hle : m ≤ n := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hm)
    exact ne_of_gt (Nat.div_pos hle (by omega))
  rw [zeroNorm_apply_of_ne_zero f hmpos, zeroNorm_apply_of_ne_zero g hnmp]

/-- **The function-level normalization invisibility** — the convolution of
two sequences is the convolution of their zero-normalizations, as functions:
at `0` both vanish, at positive `n` the previous lemma. -/
theorem dirichletConvC_eq_zeroNorm_fun (f g : ℕ → ℂ) :
    dirichletConvC f g = dirichletConvC (zeroNorm f) (zeroNorm g) := by
  funext n
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [hn, dirichletConvC_apply_zero, dirichletConvC_apply_zero]
  · exact dirichletConvC_eq_zeroNorm f g hn

/-- **The master bridge** — every convolution evaluation is the
`ArithmeticFunction` multiplication evaluation of the canonical realizations,
with no hypotheses. -/
theorem dirichletConvC_eval (f g : ℕ → ℂ) (n : ℕ) :
    dirichletConvC f g n = (afOf f * afOf g) n := by
  rw [dirichletConvC_eq_zeroNorm_fun]
  exact dirichletConvC_eq_af_mul _ _ _ _ n

/-- **The transfer** — the canonical realization of a convolution is the
product of the canonical realizations. -/
theorem afOf_conv (f g : ℕ → ℂ) :
    afOf (dirichletConvC f g) = afOf f * afOf g := by
  ext n
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [hn, afOf_apply, ArithmeticFunction.mul_apply]
    have hzn : zeroNorm (dirichletConvC f g) 0 = 0 := zeroNorm_zero _
    rw [hzn, Nat.divisorsAntidiagonal_zero, Finset.sum_empty]
  · rw [afOf_apply]
    have hzv : zeroNorm (dirichletConvC f g) n = dirichletConvC f g n :=
      zeroNorm_apply_of_ne_zero _ (ne_of_gt hn)
    rw [hzv]
    exact dirichletConvC_eval f g n

/-- **Commutativity** of the complex Dirichlet convolution. -/
theorem dirichletConvC_comm (f g : ℕ → ℂ) (n : ℕ) :
    dirichletConvC f g n = dirichletConvC g f n := by
  rw [dirichletConvC_eval, dirichletConvC_eval, mul_comm]

/-- **Associativity** of the complex Dirichlet convolution. -/
theorem dirichletConvC_assoc (f g h : ℕ → ℂ) (n : ℕ) :
    dirichletConvC (dirichletConvC f g) h n =
      dirichletConvC f (dirichletConvC g h) n := by
  rw [dirichletConvC_eval, dirichletConvC_eval, afOf_conv, afOf_conv, mul_assoc]

/-- **Right distributivity over addition**, pointwise finite-sum algebra. -/
theorem dirichletConvC_add (f₁ f₂ g : ℕ → ℂ) (n : ℕ) :
    dirichletConvC (fun m => f₁ m + f₂ m) g n =
      dirichletConvC f₁ g n + dirichletConvC f₂ g n := by
  unfold dirichletConvC
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  ring

/-- **Right distributivity over subtraction**. -/
theorem dirichletConvC_sub (f₁ f₂ g : ℕ → ℂ) (n : ℕ) :
    dirichletConvC (fun m => f₁ m - f₂ m) g n =
      dirichletConvC f₁ g n - dirichletConvC f₂ g n := by
  unfold dirichletConvC
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  ring

/-- **Left distributivity over addition**. -/
theorem dirichletConvC_add_left (f g₁ g₂ : ℕ → ℂ) (n : ℕ) :
    dirichletConvC f (fun m => g₁ m + g₂ m) n =
      dirichletConvC f g₁ n + dirichletConvC f g₂ n := by
  unfold dirichletConvC
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  ring

/-- **Left distributivity over subtraction**. -/
theorem dirichletConvC_sub_left (f g₁ g₂ : ℕ → ℂ) (n : ℕ) :
    dirichletConvC f (fun m => g₁ m - g₂ m) n =
      dirichletConvC f g₁ n - dirichletConvC f g₂ n := by
  unfold dirichletConvC
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  ring

/-- **The convolution unit** — `δ ∗ f = f` at positive `n`: the divisor sum
collapses to the `m = 1` term. -/
theorem dirichletConvC_deltaSeq (f : ℕ → ℂ) {n : ℕ} (hn : 1 ≤ n) :
    dirichletConvC deltaSeq f n = f n := by
  unfold dirichletConvC deltaSeq
  rw [Finset.sum_eq_single 1]
  · rw [if_pos rfl, one_mul]
    congr 1
    exact Nat.div_one n
  · intro m hm hm1
    rw [if_neg hm1, zero_mul]
  · intro h1
    exact absurd (Nat.one_mem_divisors.mpr (ne_of_gt hn)) h1

end ConvolutionAlgebra

section ClassicalInputs

/-! ## The two classical inputs in `dirichletConvC` form

`(Λ ∗ 1)(n) = log n` and `(μ ∗ 1)(n) = δ(n)` — the content of equations
(23.7)–(23.8) of the source, transferred from mathlib's
`ArithmeticFunction.vonMangoldt_sum` and `moebius_mul_coe_zeta`. They hold at
every `n` (at `0` both sides vanish), hence in particular for the `n ≥ 1` of
the brief's statement. These are exact finite divisor-sum identities with no
analytic content of any kind.

The algebra of the main proof is written at the function level so that the
inputs rewrite inside convolution arguments; the pointwise endpoints are
recovered by application. -/

/-- **The Möbius divisor sum in `ℤ`** — `Σ_{m ∣ n} μ(m) = 1` if `n = 1` and
`0` otherwise: the evaluation of mathlib's `moebius_mul_coe_zeta` through
`coe_mul_zeta_apply`. -/
theorem moebius_sum_divisors (n : ℕ) :
    ∑ i ∈ n.divisors, (ArithmeticFunction.moebius i : ℤ) = if n = 1 then 1 else 0 := by
  have h2 : (ArithmeticFunction.moebius * ArithmeticFunction.zeta : ArithmeticFunction ℤ) n =
      (1 : ArithmeticFunction ℤ) n := by
    rw [ArithmeticFunction.moebius_mul_coe_zeta]
  rw [ArithmeticFunction.coe_mul_zeta_apply] at h2
  rw [h2]
  exact ArithmeticFunction.one_apply.symm

/-- **The first classical input** — `(Λ ∗ 1)(n) = log n` at every `n`, the
complex-sequence form of `ArithmeticFunction.vonMangoldt_sum`. The `oneSeq`
factors collapse because every divisor complement of a positive integer is
positive. -/
theorem mangoldt_conv_one_eq_log (n : ℕ) :
    dirichletConvC mangoldtSeq oneSeq n = logSeq n := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [hn, dirichletConvC_apply_zero]
    simp [logSeq]
  · unfold dirichletConvC logSeq mangoldtSeq
    have h1 : ∀ m ∈ n.divisors, oneSeq (n / m) = 1 := by
      intro m hm
      have hmpos : 0 < m := Nat.pos_of_mem_divisors hm
      have hle : m ≤ n := Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hm)
      unfold oneSeq
      rw [if_neg]
      exact ne_of_gt (Nat.div_pos hle hmpos)
    rw [Finset.sum_congr rfl (fun m hm => by rw [h1 m hm, mul_one])]
    have hcast : (∑ m ∈ n.divisors, (ArithmeticFunction.vonMangoldt m : ℂ)) =
        ((∑ m ∈ n.divisors, ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, ArithmeticFunction.vonMangoldt_sum]

/-- **The second classical input** — `(μ ∗ 1)(n) = δ(n)` at every `n`: the
complex-sequence form of the Möbius divisor sum. -/
theorem moebius_conv_one_eq_delta (n : ℕ) :
    dirichletConvC moebiusSeq oneSeq n = deltaSeq n := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [hn, dirichletConvC_apply_zero]
    simp [deltaSeq]
  · unfold dirichletConvC deltaSeq moebiusSeq
    have h1 : ∀ m ∈ n.divisors, oneSeq (n / m) = 1 := by
      intro m hm
      have hmpos : 0 < m := Nat.pos_of_mem_divisors hm
      have hle : m ≤ n := Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hm)
      unfold oneSeq
      rw [if_neg]
      exact ne_of_gt (Nat.div_pos hle hmpos)
    rw [Finset.sum_congr rfl (fun m hm => by rw [h1 m hm, mul_one])]
    have hcast : (∑ m ∈ n.divisors, (ArithmeticFunction.moebius m : ℂ)) =
        ((∑ m ∈ n.divisors, ArithmeticFunction.moebius m : ℤ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, moebius_sum_divisors]
    split_ifs <;> norm_num

/-- **The first input at the function level** — for rewriting inside
convolution arguments. -/
theorem mangoldt_conv_one_eq_log_fun :
    dirichletConvC mangoldtSeq oneSeq = logSeq :=
  funext mangoldt_conv_one_eq_log

/-- **The second input at the function level**. -/
theorem moebius_conv_one_eq_delta_fun :
    dirichletConvC moebiusSeq oneSeq = deltaSeq :=
  funext moebius_conv_one_eq_delta

/-- **Commutativity at the function level**. -/
theorem dirichletConvC_comm_fun (f g : ℕ → ℂ) :
    dirichletConvC f g = dirichletConvC g f :=
  funext (dirichletConvC_comm f g)

/-- **Associativity at the function level**. -/
theorem dirichletConvC_assoc_fun (f g h : ℕ → ℂ) :
    dirichletConvC (dirichletConvC f g) h =
      dirichletConvC f (dirichletConvC g h) :=
  funext (dirichletConvC_assoc f g h)

/-- **The convolution unit at the function level**, for sequences vanishing
at `0` — the arithmetic-function convention of every sequence in play. -/
theorem dirichletConvC_deltaSeq_fun (f : ℕ → ℂ) (hf : f 0 = 0) :
    dirichletConvC deltaSeq f = f := by
  funext n
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [hn, dirichletConvC_apply_zero, hf]
  · exact dirichletConvC_deltaSeq f hn

/-- **`Λ = μ ∗ log`** — the inversion at the heart of Vaughan's identity,
derived (not assumed): `μ ∗ log = μ ∗ (Λ ∗ 1) = (μ ∗ 1) ∗ Λ = δ ∗ Λ = Λ`,
at the function level. The arrangement is the source's (23.7) lineage. -/
theorem mangoldt_eq_moebius_conv_log :
    mangoldtSeq = dirichletConvC moebiusSeq logSeq := by
  calc mangoldtSeq = dirichletConvC deltaSeq mangoldtSeq :=
        (dirichletConvC_deltaSeq_fun mangoldtSeq mangoldtSeq_zero).symm
    _ = dirichletConvC (dirichletConvC moebiusSeq oneSeq) mangoldtSeq := by
        rw [moebius_conv_one_eq_delta_fun]
    _ = dirichletConvC moebiusSeq (dirichletConvC oneSeq mangoldtSeq) :=
        dirichletConvC_assoc_fun _ _ _
    _ = dirichletConvC moebiusSeq (dirichletConvC mangoldtSeq oneSeq) := by
        rw [dirichletConvC_comm_fun oneSeq mangoldtSeq]
    _ = dirichletConvC moebiusSeq logSeq := by rw [mangoldt_conv_one_eq_log_fun]

end ClassicalInputs

section VaughanIdentity

/-! ## Vaughan's identity

The main derivation, at the function level so the inputs rewrite inside
convolution arguments. The arrangement is the source's (23.7)–(23.9)
literally: expand `Λ = μ ∗ log` along the truncation split of `μ`, rewrite
`log` as `1 ∗ Λ` in the `μ_{>V}` piece, split `Λ` at `U`, and apply the
Möbius inversion `(23.8)` — `μ_{>V} ∗ 1 = δ − μ_{≤V} ∗ 1` — to the small
part only. -/

/-- **The splitting of `Λ` at the function level**. -/
theorem truncMangoldt_split_fun (U : ℝ) :
    (fun m => truncMangoldtBelow U m + truncMangoldtAbove U m) = mangoldtSeq :=
  funext (truncMangoldtBelow_add_truncMangoldtAbove U)

/-- **The splitting of `μ` at the function level**. -/
theorem truncMoebius_split_fun (V : ℝ) :
    (fun m => truncMoebiusBelow V m + truncMoebiusAbove V m) = moebiusSeq :=
  funext (truncMoebiusBelow_add_truncMoebiusAbove V)

/-- **Right distributivity over addition at the function level**. -/
theorem dirichletConvC_add_fun (f₁ f₂ g : ℕ → ℂ) :
    dirichletConvC (fun m => f₁ m + f₂ m) g =
      fun n => dirichletConvC f₁ g n + dirichletConvC f₂ g n :=
  funext fun n => dirichletConvC_add f₁ f₂ g n

/-- **Left distributivity over addition at the function level**. -/
theorem dirichletConvC_add_left_fun (f g₁ g₂ : ℕ → ℂ) :
    dirichletConvC f (fun m => g₁ m + g₂ m) =
      fun n => dirichletConvC f g₁ n + dirichletConvC f g₂ n :=
  funext fun n => dirichletConvC_add_left f g₁ g₂ n

/-- **Right distributivity over subtraction at the function level**. -/
theorem dirichletConvC_sub_fun (f₁ f₂ g : ℕ → ℂ) :
    dirichletConvC (fun m => f₁ m - f₂ m) g =
      fun n => dirichletConvC f₁ g n - dirichletConvC f₂ g n :=
  funext fun n => dirichletConvC_sub f₁ f₂ g n

/-- **`oneConvTruncMangoldtAbove` is the convolution** `1 ∗ Λ_{>U}` — the
frozen divisor sum against the constant-`1` sequence: at positive divisors
`oneSeq` evaluates to the literal `1` of the frozen definition, and both
sums vanish at `0`. -/
theorem oneConv_eq_conv (U : ℝ) :
    oneConvTruncMangoldtAbove U = dirichletConvC oneSeq (truncMangoldtAbove U) := by
  funext k
  unfold oneConvTruncMangoldtAbove dirichletConvC
  apply Finset.sum_congr rfl
  intro m hm
  have hmpos : 0 < m := Nat.pos_of_mem_divisors hm
  unfold oneSeq
  rw [if_neg (ne_of_gt hmpos)]

/-- **The `μ_{>V} ∗ log` expansion** — sub-lemma A of the derivation:
`log = 1 ∗ Λ` inside the convolution, then reassociation. -/
theorem convAboveMoebius_log (V : ℝ) :
    dirichletConvC (truncMoebiusAbove V) logSeq =
      dirichletConvC (dirichletConvC (truncMoebiusAbove V) oneSeq) mangoldtSeq := by
  conv_lhs => rw [← mangoldt_conv_one_eq_log_fun]
  rw [dirichletConvC_comm_fun mangoldtSeq oneSeq]
  rw [← dirichletConvC_assoc_fun]

/-- **The (23.8) substitution at the function level** — `μ_{>V} ∗ 1 = δ −
μ_{≤V} ∗ 1`: the two pieces sum to `μ ∗ 1 = δ` by distributivity backwards
along the truncation split. -/
theorem convAboveMoebius_one (V : ℝ) :
    dirichletConvC (truncMoebiusAbove V) oneSeq =
      fun m => deltaSeq m - dirichletConvC (truncMoebiusBelow V) oneSeq m := by
  have h1 : (fun m => dirichletConvC (truncMoebiusBelow V) oneSeq m +
      dirichletConvC (truncMoebiusAbove V) oneSeq m) = deltaSeq := by
    rw [← dirichletConvC_add_fun, truncMoebius_split_fun]
    exact moebius_conv_one_eq_delta_fun
  funext m
  have hm := congrFun h1 m
  linear_combination hm

/-- **The small-part substitution** — `(μ_{>V} ∗ 1) ∗ Λ_{≤U}` expands along
(23.8) to `Λ_{≤U} − (μ_{≤V} ∗ 1) ∗ Λ_{≤U}`: right-distributivity over the
subtraction, then the convolution unit. -/
theorem convAboveMoebius_one_small (U V : ℝ) :
    dirichletConvC (dirichletConvC (truncMoebiusAbove V) oneSeq) (truncMangoldtBelow U) =
      fun n => truncMangoldtBelow U n -
        dirichletConvC (dirichletConvC (truncMoebiusBelow V) oneSeq) (truncMangoldtBelow U) n := by
  calc dirichletConvC (dirichletConvC (truncMoebiusAbove V) oneSeq) (truncMangoldtBelow U)
      = dirichletConvC (fun m => deltaSeq m - dirichletConvC (truncMoebiusBelow V) oneSeq m)
        (truncMangoldtBelow U) := by rw [convAboveMoebius_one]
    _ = fun n => dirichletConvC deltaSeq (truncMangoldtBelow U) n -
        dirichletConvC (dirichletConvC (truncMoebiusBelow V) oneSeq) (truncMangoldtBelow U) n :=
        dirichletConvC_sub_fun _ _ _
    _ = fun n => truncMangoldtBelow U n -
        dirichletConvC (dirichletConvC (truncMoebiusBelow V) oneSeq) (truncMangoldtBelow U) n := by
        rw [dirichletConvC_deltaSeq_fun (truncMangoldtBelow U) (truncMangoldtBelow_zero U)]

/-- **The small-piece rearrangement** — `(μ_{≤V} ∗ 1) ∗ Λ_{≤U}` is
`(μ_{≤V} ∗ Λ_{≤U}) ∗ 1`, the association/commutation chain of the final
shape. -/
theorem rearrange_small_piece (U V : ℝ) :
    dirichletConvC (dirichletConvC (truncMoebiusBelow V) oneSeq) (truncMangoldtBelow U) =
      dirichletConvC (dirichletConvC (truncMoebiusBelow V) (truncMangoldtBelow U)) oneSeq := by
  rw [dirichletConvC_assoc_fun, dirichletConvC_comm_fun oneSeq (truncMangoldtBelow U),
    ← dirichletConvC_assoc_fun]

/-- **The flat-piece rearrangement** — `(μ_{>V} ∗ 1) ∗ Λ_{>U}` is
`(1 ∗ Λ_{>U}) ∗ μ_{>V}`, the frozen `lambdaFlat` convolution shape. -/
theorem rearrange_flat_piece (U V : ℝ) :
    dirichletConvC (dirichletConvC (truncMoebiusAbove V) oneSeq) (truncMangoldtAbove U) =
      dirichletConvC (dirichletConvC oneSeq (truncMangoldtAbove U)) (truncMoebiusAbove V) := by
  rw [dirichletConvC_assoc_fun,
    dirichletConvC_comm_fun (truncMoebiusAbove V) (dirichletConvC oneSeq (truncMangoldtAbove U))]

/-- **The `Λ`-split of the flat source** — `(μ_{>V} ∗ 1) ∗ Λ` distributes
over the truncation split of `Λ` at `U`. -/
theorem convAboveMoebius_one_mangoldt_split (U V : ℝ) :
    dirichletConvC (dirichletConvC (truncMoebiusAbove V) oneSeq) mangoldtSeq =
      fun n => dirichletConvC (dirichletConvC (truncMoebiusAbove V) oneSeq) (truncMangoldtBelow U) n +
        dirichletConvC (dirichletConvC (truncMoebiusAbove V) oneSeq) (truncMangoldtAbove U) n := by
  rw [← truncMangoldt_split_fun U]
  exact dirichletConvC_add_left_fun _ _ _

/-- **Vaughan's identity, master assembly at the function level** — the exact
algebra of Lemma 23.1 (23.9): `Λ` expanded along the inversion and the
truncation splits, the `μ_{>V}` piece rewritten through `log = 1 ∗ Λ`, split
at `U`, the small part opened by (23.8), and the pieces rearranged to the
final shape. The `lambdaFlat` convolution appears through the frozen
`oneConvTruncMangoldtAbove`, which is exactly `1 ∗ Λ_{>U}` by
`oneConv_eq_conv`. -/
theorem vaughan_identity_fun (U V : ℝ) :
    mangoldtSeq = fun n => truncMangoldtBelow U n +
      dirichletConvC (truncMoebiusBelow V) logSeq n -
      dirichletConvC (dirichletConvC (truncMoebiusBelow V) (truncMangoldtBelow U)) oneSeq n +
      dirichletConvC (oneConvTruncMangoldtAbove U) (truncMoebiusAbove V) n := by
  have stepA : mangoldtSeq =
      fun n => dirichletConvC (truncMoebiusBelow V) logSeq n +
        dirichletConvC (truncMoebiusAbove V) logSeq n := by
    calc mangoldtSeq = dirichletConvC moebiusSeq logSeq := mangoldt_eq_moebius_conv_log
      _ = dirichletConvC (fun m => truncMoebiusBelow V m + truncMoebiusAbove V m) logSeq := by
          rw [← truncMoebius_split_fun]
      _ = fun n => dirichletConvC (truncMoebiusBelow V) logSeq n +
            dirichletConvC (truncMoebiusAbove V) logSeq n := dirichletConvC_add_fun _ _ _
  have stepB : dirichletConvC (truncMoebiusAbove V) logSeq =
      fun n => truncMangoldtBelow U n -
        dirichletConvC (dirichletConvC (truncMoebiusBelow V) oneSeq) (truncMangoldtBelow U) n +
        dirichletConvC (dirichletConvC (truncMoebiusAbove V) oneSeq) (truncMangoldtAbove U) n := by
    calc dirichletConvC (truncMoebiusAbove V) logSeq
        = dirichletConvC (dirichletConvC (truncMoebiusAbove V) oneSeq) mangoldtSeq :=
          convAboveMoebius_log V
      _ = fun n => dirichletConvC (dirichletConvC (truncMoebiusAbove V) oneSeq)
            (truncMangoldtBelow U) n +
            dirichletConvC (dirichletConvC (truncMoebiusAbove V) oneSeq)
              (truncMangoldtAbove U) n :=
          convAboveMoebius_one_mangoldt_split U V
      _ = fun n => truncMangoldtBelow U n -
            dirichletConvC (dirichletConvC (truncMoebiusBelow V) oneSeq) (truncMangoldtBelow U) n +
            dirichletConvC (dirichletConvC (truncMoebiusAbove V) oneSeq) (truncMangoldtAbove U) n := by
          rw [convAboveMoebius_one_small U V]
  calc mangoldtSeq = fun n => dirichletConvC (truncMoebiusBelow V) logSeq n +
        dirichletConvC (truncMoebiusAbove V) logSeq n := stepA
    _ = fun n => truncMangoldtBelow U n +
        dirichletConvC (truncMoebiusBelow V) logSeq n -
        dirichletConvC (dirichletConvC (truncMoebiusBelow V) (truncMangoldtBelow U)) oneSeq n +
        dirichletConvC (oneConvTruncMangoldtAbove U) (truncMoebiusAbove V) n := by
        rw [stepB, rearrange_small_piece U V, rearrange_flat_piece U V, ← oneConv_eq_conv U]
        funext m
        ring

/-- **Vaughan's identity** — Lemma 23.1, equation (23.9) of Koukoulopoulos
(GSM 203, book page 237), machine-checked as exact algebra of finite divisor
sums, for every real `U` and `V` and every `n ≥ 1`:

`Λ(n) = Λ_{≤U}(n) + (μ_{≤V} ∗ log)(n) − ((μ_{≤V} ∗ Λ_{≤U}) ∗ 1)(n) + Λ♭(n)`

with `Λ♭` exactly the frozen `lambdaFlat`. No hypothesis on `U, V` beyond
reality; no analytic content of any kind — the proof is the four-line
expansion of the source through the machine-checked convolution algebra and
the two classical inputs. -/
theorem vaughan_identity (U V : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    mangoldtSeq n = truncMangoldtBelow U n +
      dirichletConvC (truncMoebiusBelow V) logSeq n -
      dirichletConvC (dirichletConvC (truncMoebiusBelow V) (truncMangoldtBelow U)) oneSeq n +
      lambdaFlat U V n := by
  have h := congrFun (vaughan_identity_fun U V) n
  rw [h]
  rfl

end VaughanIdentity

section LambdaSharp

/-! ## The complement `lambdaSharp`

The object the type-I brief consumes: everything in `Λ` except the type-II
piece `Λ♭`. *Convention record* (§19.1): the book's `Λ♯` ((23.10), book page
237) is only the two type-I pieces `μ_{≤V} ∗ log − (Λ_{≤U} ∗ μ_{≤V}) ∗ 1`;
the complement `Λ − Λ♭` additionally carries `Λ_{≤U}`, three short pieces.
The project name `lambdaSharp` is the **complement**, not the book's `Λ♯` —
the difference is the `Λ_{≤U}` summand, recorded here and in §19.1. -/

/-- **The complement of `Λ♭`** — `Λ − Λ♭` pointwise, the object whose pieces
are all of type-I or trivially bounded shape. -/
def lambdaSharp (U V : ℝ) (n : ℕ) : ℂ := mangoldtSeq n - lambdaFlat U V n

/-- **The complement is the three short pieces** — the rearrangement of
`vaughan_identity`: `Λ − Λ♭ = Λ_{≤U} + (μ_{≤V} ∗ log) − ((μ_{≤V} ∗ Λ_{≤U}) ∗ 1)`.
Exact algebra, no content beyond the identity itself. -/
theorem lambdaSharp_eq_short_pieces (U V : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    lambdaSharp U V n = truncMangoldtBelow U n +
      dirichletConvC (truncMoebiusBelow V) logSeq n -
      dirichletConvC (dirichletConvC (truncMoebiusBelow V) (truncMangoldtBelow U)) oneSeq n := by
  unfold lambdaSharp
  have h := vaughan_identity U V hn
  linear_combination h

end LambdaSharp

section CoprimalityFactorization

/-! ## The coprimality factorization

Brief 60's dependency map lists `1_{(kℓ,r)=1} = 1_{(k,r)=1}·1_{(ℓ,r)=1}` as
"not yet machine-checked" — here it is, through `Nat.coprime_mul_iff_left`,
and with it the factorization of `Λ♭ · 1_{(·,r)=1}` into the restricted
pieces that Corollary 26.7's α_j, β_j carry. Exact algebra throughout. -/

/-- **The coprimality indicator** `1_{(n,r)=1}` as a complex-valued sequence
in `n`, parametrized by `r`. -/
def coprimeInd (r n : ℕ) : ℂ := if Nat.Coprime n r then 1 else 0

/-- **The multiplicativity of the coprimality indicator over a divisor
split** — for `k ∣ n`, `1_{(k,r)=1}·1_{(n/k,r)=1} = 1_{(n,r)=1}`: the exact
pointwise form of the indicator identity. Both directions of the coprimality
transfer appear: forward through `Nat.coprime_mul_iff_left` with
`k·(n/k) = n`, backward through divisors of a coprime being coprime. -/
theorem coprimeInd_mul_of_mem_divisors {n k r : ℕ} (hk : k ∈ n.divisors) :
    coprimeInd r k * coprimeInd r (n / k) = coprimeInd r n := by
  unfold coprimeInd
  have hkdvd : k ∣ n := Nat.dvd_of_mem_divisors hk
  by_cases hcop : Nat.Coprime n r
  · have hkcop : Nat.Coprime k r := hcop.coprime_dvd_left hkdvd
    have hnkcop : Nat.Coprime (n / k) r := by
      have hdvd2 : n / k ∣ n := ⟨k, (Nat.mul_div_cancel' hkdvd).symm.trans (Nat.mul_comm _ _)⟩
      exact hcop.coprime_dvd_left hdvd2
    rw [if_pos hkcop, if_pos hnkcop, if_pos hcop, one_mul]
  · rw [if_neg hcop]
    by_cases hkcop : Nat.Coprime k r
    · have hnkcop : ¬ Nat.Coprime (n / k) r := by
        intro hcontra
        have hmul : (k * (n / k)).Coprime r := Nat.coprime_mul_iff_left.mpr ⟨hkcop, hcontra⟩
        rw [Nat.mul_div_cancel' hkdvd] at hmul
        exact hcop hmul
      rw [if_pos hkcop, if_neg hnkcop, mul_zero]
    · rw [if_neg hkcop, zero_mul]

/-- **The coprimality factorization of `Λ♭`** — WS2.1 of the brief:
`Λ♭(n)·1_{(n,r)=1}` equals the divisor sum of the restricted pieces. The
proof is one stroke of sum algebra: the indicator factors into each term by
the multiplicativity lemma, and the factors redistribute by commutativity. -/
theorem lambdaFlat_mul_coprime_indicator (U V : ℝ) (r n : ℕ) :
    lambdaFlat U V n * coprimeInd r n =
      ∑ k ∈ n.divisors, (oneConvTruncMangoldtAbove U k * coprimeInd r k) *
        (truncMoebiusAbove V (n / k) * coprimeInd r (n / k)) := by
  unfold lambdaFlat
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← coprimeInd_mul_of_mem_divisors hk]
  ring

end CoprimalityFactorization

section DyadicDecomposition

/-! ## The dyadic decomposition of `Λ♭`

Corollary 26.7's construction as exact identities (§19.1 item 2): the pieces
`α_j`, `β_j` verbatim, and the decomposition of `Λ♭ · 1_{(·,r)=1}` into
their convolutions over `j ∈ [1, ⌊log₂ x⌋ + 1]`. The cutoff on `ℓ` never
removes a term — `cutoff_automatic` machine-checks that it is automatic, not
an approximation — and the decomposition is an unconditional equality for
`1 ≤ n ≤ x`. Exact finite algebra throughout. -/

/-- **Dyadic block existence** — every `k` with `2 ≤ k ≤ x` lies in a block
`(2^{j-1}, 2^j]` with `j ∈ [1, ⌊log₂ x⌋ + 1]`. Constructive: the block index
is read off `Nat.log 2 k`, with the boundary case `k = 2^t` taking the
earlier block. -/
theorem block_exists (x k : ℕ) (hx : 1 ≤ x) (hk2 : 2 ≤ k) (hkx : k ≤ x) :
    ∃ j ∈ Finset.Icc 1 (Nat.log 2 x + 1), 2^(j-1) < k ∧ k ≤ 2^j := by
  set t := Nat.log 2 k with ht
  have htge : 2^t ≤ k := Nat.pow_log_le_self 2 (by omega)
  have htlt : k < 2^(t+1) := Nat.lt_pow_succ_log_self (by norm_num) k
  have ht1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · rw [h0] at htlt; simp at htlt; omega
    · exact hpos
  have htB : t ≤ Nat.log 2 x := by
    have h1 : 2^t ≤ x := htge.trans hkx
    have h2 : x < 2^(Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
    have h3 : 2^t < 2^(Nat.log 2 x + 1) := lt_of_le_of_lt h1 h2
    have h4 : t < Nat.log 2 x + 1 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h3
    omega
  rcases lt_or_eq_of_le htge with htless | hteq
  · refine ⟨t + 1, ?_, ?_, ?_⟩
    · simp only [Finset.mem_Icc]
      exact ⟨by omega, by omega⟩
    · have htm : (t + 1) - 1 = t := by omega
      rw [htm]; exact htless
    · exact le_of_lt htlt
  · refine ⟨t, ?_, ?_, ?_⟩
    · simp only [Finset.mem_Icc]
      exact ⟨ht1, by omega⟩
    · have hpowlt : 2^(t-1) < 2^t := Nat.pow_lt_pow_right (by norm_num) (by omega)
      rw [hteq] at hpowlt
      exact hpowlt
    · rw [hteq]

/-- **The cutoff never removes a term** — the exactness content of the
dyadic decomposition: for `k` a divisor of `n` in the block `(2^{j-1}, 2^j]`,
the cofactor `ℓ = n/k` satisfies `ℓ ≤ x / 2^{j-1}` *automatically* — natural
division, no approximation. The chain: `ℓ·2^{j-1} ≤ ℓ·(2^{j-1}+1) ≤ ℓ·k = n
≤ x`. -/
theorem cutoff_automatic (x n k j : ℕ) (hn : 1 ≤ n) (hnx : n ≤ x)
    (hk : k ∈ n.divisors) (hblock : 2^(j-1) < k) :
    n / k ≤ x / 2^(j-1) := by
  have hkdvd : k ∣ n := Nat.dvd_of_mem_divisors hk
  have hkpos : 0 < k := Nat.pos_of_mem_divisors hk
  have hklmul : k * (n / k) = n := Nat.mul_div_cancel' hkdvd
  have chain : (n / k) * 2^(j-1) ≤ x := by
    calc (n / k) * 2^(j-1) ≤ (n / k) * (2^(j-1) + 1) :=
          Nat.mul_le_mul_left _ (Nat.le_succ _)
      _ ≤ (n / k) * k := Nat.mul_le_mul_left _ hblock
      _ = k * (n / k) := Nat.mul_comm _ _
      _ = n := hklmul
      _ ≤ x := hnx
  exact (Nat.le_div_iff_mul_le (pow_pos (by norm_num : (0:ℕ) < 2) _)).mpr chain

/-- **The dyadic piece `α_j`** of Corollary 26.7, verbatim from the source
(§19.1): `(1 ∗ Λ_{>U})(k)·1_{2^{j−1} < k ≤ 2^j}·1_{(k,r)=1}`, the block
condition in natural arithmetic. -/
def vaughanAlpha (U : ℝ) (r j k : ℕ) : ℂ :=
  oneConvTruncMangoldtAbove U k *
    (if (2^(j-1) < k ∧ k ≤ 2^j) then (1:ℂ) else 0) *
    coprimeInd r k

/-- **The dyadic piece `β_j`** of Corollary 26.7, verbatim:
`μ_{>V}(ℓ)·1_{ℓ ≤ x/2^{j−1}}·1_{(ℓ,r)=1}`, the cutoff in natural division. -/
def vaughanBeta (V : ℝ) (r x j ℓ : ℕ) : ℂ :=
  truncMoebiusAbove V ℓ *
    (if ℓ ≤ x / 2^(j-1) then (1:ℂ) else 0) *
    coprimeInd r ℓ

/-- **`(1 ∗ Λ_{>U})(1) = 0`** — the covering gap at `k = 1` is invisible
because `Λ(1) = 0` already kills the convolution factor there: the divisors
of `1` are `{1}` alone, and `Λ_{>U}(1) = 0` whatever `U` is. -/
theorem oneConv_apply_one (U : ℝ) : oneConvTruncMangoldtAbove U 1 = 0 := by
  unfold oneConvTruncMangoldtAbove
  rw [Nat.divisors_one, Finset.sum_singleton, Nat.div_one, one_mul]
  unfold truncMangoldtAbove
  split_ifs with h
  · exact_mod_cast ArithmeticFunction.vonMangoldt_apply_one
  · rfl

/-- **The per-divisor collapse** — the heart of the decomposition: at each
divisor `k` of `n`, the sum over the dyadic index collapses to the single
block containing `k`, whose cutoff indicator is automatic. At `k = 1` every
piece vanishes with the convolution factor. -/
theorem dyadic_piece_collapse (U V : ℝ) (r x n k : ℕ) (hx : 1 ≤ x) (hn : 1 ≤ n)
    (hnx : n ≤ x) (hk : k ∈ n.divisors) :
    ∑ j ∈ Finset.Icc 1 (Nat.log 2 x + 1),
      vaughanAlpha U r j k * vaughanBeta V r x j (n / k) =
      (oneConvTruncMangoldtAbove U k * coprimeInd r k) *
        (truncMoebiusAbove V (n / k) * coprimeInd r (n / k)) := by
  have hkdvd : k ∣ n := Nat.dvd_of_mem_divisors hk
  have hkpos : 0 < k := Nat.pos_of_mem_divisors hk
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · have hk_eq1 : k = 1 := by omega
    subst hk_eq1
    have hone : oneConvTruncMangoldtAbove U 1 = 0 := oneConv_apply_one U
    have hsum0 : ∑ j ∈ Finset.Icc 1 (Nat.log 2 x + 1),
        vaughanAlpha U r j 1 * vaughanBeta V r x j (n / 1) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp only [vaughanAlpha, hone]
      ring
    rw [hsum0, hone]
    ring
  · have hkx : k ≤ x := (Nat.le_of_dvd hn hkdvd).trans hnx
    obtain ⟨j0, hj0mem, hj0lt, hj0le⟩ := block_exists x k hx hk2 hkx
    rw [Finset.sum_eq_single j0]
    · unfold vaughanAlpha vaughanBeta
      rw [if_pos ⟨hj0lt, hj0le⟩,
        if_pos (cutoff_automatic x n k j0 hn hnx hk hj0lt)]
      ring
    · intro j hj hjne
      unfold vaughanAlpha
      have hblockfalse : ¬ (2^(j-1) < k ∧ k ≤ 2^j) := by
        rcases Nat.lt_or_ge j j0 with hlt | hge
        · intro hcon
          have hjj : j ≤ j0 - 1 := by omega
          have hp1 : 2^j ≤ 2^(j0-1) := Nat.pow_le_pow_right (by norm_num) hjj
          exact absurd (hcon.2.trans hp1) (not_le.mpr hj0lt)
        · intro hcon
          have hjj : j0 + 1 ≤ j := by omega
          have hjm : j0 ≤ j - 1 := by omega
          have hp1 : 2^j0 ≤ 2^(j-1) := Nat.pow_le_pow_right (by norm_num) hjm
          exact absurd (hj0le.trans hp1) (not_le.mpr hcon.1)
      rw [if_neg hblockfalse]
      ring
    · intro hnotmem
      exact absurd hj0mem hnotmem

/-- **The dyadic decomposition of `Λ♭`** — WS2.3 of the brief, the exact
identity behind Corollary 26.7's opening line: for `1 ≤ n ≤ x`,

`Λ♭(n)·1_{(n,r)=1} = Σ_{j ∈ [1, ⌊log₂ x⌋+1]} (α_j ∗ β_j)(n)`.

The equality is exact and unconditional within the range — the cutoff on `ℓ`
is automatic by `cutoff_automatic`, never an approximation — and every
divisor `k ≥ 2` of `n` lies in exactly one block, visible in the proof's
per-divisor collapse. -/
theorem lambdaFlat_dyadic_decomposition (U V : ℝ) (r x n : ℕ)
    (hx : 1 ≤ x) (hn : 1 ≤ n) (hnx : n ≤ x) :
    lambdaFlat U V n * coprimeInd r n =
      ∑ j ∈ Finset.Icc 1 (Nat.log 2 x + 1),
        dirichletConvC (vaughanAlpha U r j) (vaughanBeta V r x j) n := by
  rw [lambdaFlat_mul_coprime_indicator]
  have hexpand : ∀ j ∈ Finset.Icc 1 (Nat.log 2 x + 1),
      dirichletConvC (vaughanAlpha U r j) (vaughanBeta V r x j) n =
        ∑ k ∈ n.divisors, vaughanAlpha U r j k * vaughanBeta V r x j (n / k) :=
    fun j hj => rfl
  rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  exact (dyadic_piece_collapse U V r x n k hx hn hnx hk).symm

end DyadicDecomposition

section NormSupport

/-! ## Norm and support facts — what the type-II engine consumes

The inputs that Theorem 26.6's hypotheses and right-hand side need for
each dyadic piece (§19.1 item 2): the `(1 ∗ Λ_{>U})` factor's norm bound
`≤ log k`, its vanishing below the truncation, the support ranges of
`α_j` and `β_j` in exactly the `Finset.Icc` form of
`typeIICharacterSumCorrected_obligation`'s hypotheses, and the `ℓ²`
bounds. Exact finite algebra and real-analysis arithmetic throughout. -/

/-- **Pointwise norm bound on the truncation** —
`‖Λ_{>U}(d)‖ ≤ Λ(d)`: either the truncation keeps the value, whose norm
is itself since `Λ(d) ≥ 0` (the coercion dance is `RCLike.norm_ofReal`
through the `change`-resolvable `RCLike`/`Complex` `ofReal` split), or it
zeros it. -/
theorem norm_truncMangoldtAbove_le (U : ℝ) (d : ℕ) :
    ‖truncMangoldtAbove U d‖ ≤ (ArithmeticFunction.vonMangoldt d : ℝ) := by
  unfold truncMangoldtAbove
  split_ifs with h
  · change ‖RCLike.ofReal (ArithmeticFunction.vonMangoldt d)‖ ≤ _
    rw [RCLike.norm_ofReal]
    exact le_of_eq (abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg)
  · rw [norm_zero]
    exact ArithmeticFunction.vonMangoldt_nonneg

/-- **WS3.1 — the divisor-sum norm bound** — `‖(1 ∗ Λ_{>U})(k)‖ ≤ log k`
for `k ≥ 1`: the triangle inequality, the pointwise truncation bound, the
complement reindexing `Σ_{m|k} f(k/m) = Σ_{m|k} f(m)` (mathlib's
`Nat.sum_div_divisors`), and the full divisor-sum identity
`Σ_{d|k} Λ(d) = log k`. Holds because `Λ ≥ 0` and the truncation can only
shrink terms. -/
theorem oneConvTruncMangoldtAbove_norm_le_log (U : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ‖oneConvTruncMangoldtAbove U k‖ ≤ Real.log k := by
  unfold oneConvTruncMangoldtAbove
  calc ‖∑ m ∈ k.divisors, (1:ℂ) * truncMangoldtAbove U (k / m)‖
      ≤ ∑ m ∈ k.divisors, ‖(1:ℂ) * truncMangoldtAbove U (k / m)‖ :=
        norm_sum_le _ _
    _ = ∑ m ∈ k.divisors, ‖truncMangoldtAbove U (k / m)‖ := by
        apply Finset.sum_congr rfl
        intro m hm
        simp [norm_one]
    _ ≤ ∑ m ∈ k.divisors, (ArithmeticFunction.vonMangoldt (k / m) : ℝ) := by
        apply Finset.sum_le_sum
        intro m hm
        exact norm_truncMangoldtAbove_le U (k / m)
    _ = ∑ m ∈ k.divisors, (ArithmeticFunction.vonMangoldt m : ℝ) :=
        Nat.sum_div_divisors k (fun d => (ArithmeticFunction.vonMangoldt d : ℝ))
    _ = Real.log k := ArithmeticFunction.vonMangoldt_sum

/-- **WS3.2 — the truncation vanishes below `U`** — `(1 ∗ Λ_{>U})(k) = 0`
when `k ≤ U`: every complementary divisor `k/m ≤ k ≤ U`, so each
truncated term is zero. -/
theorem oneConvTruncMangoldtAbove_eq_zero_of_le (U : ℝ) {k : ℕ} (hk : (k : ℝ) ≤ U) :
    oneConvTruncMangoldtAbove U k = 0 := by
  unfold oneConvTruncMangoldtAbove
  apply Finset.sum_eq_zero
  intro m hm
  have hmp : 1 ≤ m := Nat.pos_of_mem_divisors hm
  have hdiv : k / m ≤ k := Nat.div_le_self k m
  have h1 : ((k / m : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hdiv
  have hnot : ¬ (U < ((k / m : ℕ) : ℝ)) := by linarith
  unfold truncMangoldtAbove
  rw [if_neg hnot]
  exact mul_zero 1

/-- **WS3.3 — the `α` support**, in exactly the form of
`typeIICharacterSumCorrected_obligation`'s support hypothesis with
`M = 2^j`: `α_j` vanishes outside `Finset.Icc 1 (2^j)`. At `k = 0` the
divisor sum is empty; at `k > 2^j` the block indicator is off. -/
theorem vaughanAlpha_eq_zero_of_not_mem (U : ℝ) (r j k : ℕ)
    (hk : k ∉ Finset.Icc 1 (2^j)) : vaughanAlpha U r j k = 0 := by
  unfold vaughanAlpha
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · subst hk0
    have hz : oneConvTruncMangoldtAbove U 0 = 0 := by
      unfold oneConvTruncMangoldtAbove
      rw [Nat.divisors_zero, Finset.sum_empty]
    rw [hz]
    ring
  · have hgt : 2^j < k := by
      have hnotmem : ¬ (1 ≤ k ∧ k ≤ 2^j) := fun hcon => hk (Finset.mem_Icc.mpr hcon)
      omega
    have hfalse : ¬ (2^(j-1) < k ∧ k ≤ 2^j) := fun hcon => absurd hcon.2 (not_le.mpr hgt)
    rw [if_neg hfalse]
    ring

/-- **WS3.3 — the `β` support**, with `N = x / 2^{j-1}` (natural
division): `β_j` vanishes outside `Finset.Icc 1 (x / 2^{j-1})`. -/
theorem vaughanBeta_eq_zero_of_not_mem (V : ℝ) (r x j ℓ : ℕ)
    (hℓ : ℓ ∉ Finset.Icc 1 (x / 2^(j-1))) : vaughanBeta V r x j ℓ = 0 := by
  unfold vaughanBeta
  rcases Nat.eq_zero_or_pos ℓ with hℓ0 | hℓpos
  · subst hℓ0
    rw [truncMoebiusAbove_zero]
    ring
  · have hgt : x / 2^(j-1) < ℓ := by
      have hnotmem : ¬ (1 ≤ ℓ ∧ ℓ ≤ x / 2^(j-1)) :=
        fun hcon => hℓ (Finset.mem_Icc.mpr hcon)
      omega
    rw [if_neg (not_le.mpr hgt)]
    ring

/-- **`2^j = 2·2^{j-1}` for `j ≥ 1`** — the power arithmetic behind the
block count. -/
theorem pow_two_eq_two_mul_pred (j : ℕ) (hj : 1 ≤ j) : 2^j = 2 * 2^(j-1) := by
  conv_lhs => rw [← Nat.sub_add_cancel hj]
  rw [pow_add, pow_one]
  exact mul_comm _ _

/-- **The dyadic block cardinality** — `(2^{j-1}, 2^j]` carries exactly
`2^{j-1}` integers: `2^j − 2^{j-1} = 2^{j-1}`. This is where the
dyadic decomposition's saving lives. -/
theorem card_dyadic_block (j : ℕ) (hj : 1 ≤ j) :
    (Finset.Ioc (2^(j-1)) (2^j)).card = 2^(j-1) := by
  rw [Nat.card_Ioc, pow_two_eq_two_mul_pred j hj]
  omega

/-- **The block sits inside the engine's range** —
`Finset.Ioc (2^{j-1}) (2^j) ⊆ Finset.Icc 1 (2^j)` for `j ≥ 1`. -/
theorem dyadic_block_subset_Icc (j : ℕ) (hj : 1 ≤ j) :
    Finset.Ioc (2^(j-1)) (2^j) ⊆ Finset.Icc 1 (2^j) := by
  intro k hk
  simp only [Finset.mem_Ioc] at hk
  simp only [Finset.mem_Icc]
  have h2pos : 1 ≤ 2^(j-1) := Nat.one_le_pow _ _ (by norm_num)
  exact ⟨by omega, hk.2⟩

/-- **`log k ≤ j·log 2` for `1 ≤ k ≤ 2^j`** — the logarithm monotonicity
chain with `log(2^j) = j·log 2`. -/
theorem log_le_j_mul_log2 (j k : ℕ) (hk : k ≤ 2^j) (hkpos : 1 ≤ k) :
    Real.log k ≤ (j : ℝ) * Real.log 2 := by
  have h1 : Real.log (k : ℝ) ≤ Real.log ((2^j : ℕ) : ℝ) := by
    apply Real.log_le_log
    · exact_mod_cast hkpos
    · exact_mod_cast hk
  have h2 : Real.log ((2^j : ℕ) : ℝ) = (j : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  linarith

/-- **`‖μ(ℓ)‖ ≤ 1`** — the complex norm of the Möbius value, through
`Complex.norm_intCast` and the integer bound `|μ| ≤ 1`. -/
theorem moebius_cast_norm_le_one (ℓ : ℕ) :
    ‖((ArithmeticFunction.moebius ℓ : ℤ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  have habs : |ArithmeticFunction.moebius ℓ| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
  rw [← Int.cast_abs]
  exact_mod_cast habs

/-- **`‖μ_{>V}(ℓ)‖ ≤ 1`** — the truncation can only shrink. -/
theorem norm_truncMoebiusAbove_le_one (V : ℝ) (ℓ : ℕ) :
    ‖truncMoebiusAbove V ℓ‖ ≤ 1 := by
  unfold truncMoebiusAbove
  split_ifs with h
  · exact moebius_cast_norm_le_one ℓ
  · rw [norm_zero]
    exact zero_le_one

/-- **`‖1_{(k,r)=1}‖ ≤ 1`** — the coprimality indicator is `0` or `1`. -/
theorem coprimeInd_norm_le_one (r k : ℕ) : ‖coprimeInd r k‖ ≤ 1 := by
  unfold coprimeInd
  split_ifs <;> simp [norm_one, norm_zero]

/-- **The `α` norm factorization** — the indicators factor out of the
norm at cost at most `1`: `‖α_j(k)‖ ≤ ‖(1 ∗ Λ_{>U})(k)‖`. -/
theorem vaughanAlpha_norm_le_oneConv (U : ℝ) (r j k : ℕ) :
    ‖vaughanAlpha U r j k‖ ≤ ‖oneConvTruncMangoldtAbove U k‖ := by
  unfold vaughanAlpha
  rw [norm_mul, norm_mul]
  have hb : ‖(if 2^(j-1) < k ∧ k ≤ 2^j then (1:ℂ) else 0)‖ ≤ 1 := by
    split_ifs <;> simp [norm_one, norm_zero]
  have hc : ‖coprimeInd r k‖ ≤ 1 := coprimeInd_norm_le_one r k
  have hA : 0 ≤ ‖oneConvTruncMangoldtAbove U k‖ := norm_nonneg _
  have hCn : 0 ≤ ‖coprimeInd r k‖ := norm_nonneg _
  have hBC : ‖(if 2^(j-1) < k ∧ k ≤ 2^j then (1:ℂ) else 0)‖ * ‖coprimeInd r k‖ ≤ 1 := by
    have hstep := mul_le_mul hb hc hCn zero_le_one
    rwa [one_mul] at hstep
  calc ‖oneConvTruncMangoldtAbove U k‖ *
        ‖if 2^(j-1) < k ∧ k ≤ 2^j then (1:ℂ) else 0‖ * ‖coprimeInd r k‖
      = ‖oneConvTruncMangoldtAbove U k‖ *
          (‖if 2^(j-1) < k ∧ k ≤ 2^j then (1:ℂ) else 0‖ * ‖coprimeInd r k‖) := by
        ring
    _ ≤ ‖oneConvTruncMangoldtAbove U k‖ * 1 :=
        mul_le_mul_of_nonneg_left hBC hA
    _ = ‖oneConvTruncMangoldtAbove U k‖ := mul_one _

/-- **WS3.4 — the `α` `ℓ²` bound** — the engine's right-hand-side input
with `M = 2^j`:

`Σ_{k ∈ [1, 2^j]} ‖α_j(k)‖² ≤ 2^{j-1}·(j·log 2)²`.

The chain: terms outside the block vanish exactly (the support), each
surviving term is at most `(j·log 2)²` (the norm factorization, the
divisor-sum bound, and `log k ≤ j·log 2`), and the block carries exactly
`2^{j-1}` integers. -/
theorem vaughanAlpha_sum_norm_sq_le (U : ℝ) (r j : ℕ) (hj : 1 ≤ j) :
    ∑ k ∈ Finset.Icc 1 (2^j), ‖vaughanAlpha U r j k‖^2 ≤
      (2:ℝ)^(j-1) * ((j : ℝ) * Real.log 2)^2 := by
  have hvanish : ∀ k ∈ Finset.Icc 1 (2^j),
      k ∉ Finset.Ioc (2^(j-1)) (2^j) → ‖vaughanAlpha U r j k‖^2 = 0 := by
    intro k hkmem hknot
    have hfalse : ¬ (2^(j-1) < k ∧ k ≤ 2^j) :=
      fun hcon => hknot (Finset.mem_Ioc.mpr hcon)
    have hz : vaughanAlpha U r j k = 0 := by
      simp only [vaughanAlpha]
      rw [if_neg hfalse]
      ring
    rw [hz]
    simp
  rw [(Finset.sum_subset (dyadic_block_subset_Icc j hj) hvanish).symm]
  calc ∑ k ∈ Finset.Ioc (2^(j-1)) (2^j), ‖vaughanAlpha U r j k‖^2
      ≤ ∑ k ∈ Finset.Ioc (2^(j-1)) (2^j), ((j : ℝ) * Real.log 2)^2 := by
        apply Finset.sum_le_sum
        intro k hk
        simp only [Finset.mem_Ioc] at hk
        have hk1 : 1 ≤ k := by
          have h2pos : 1 ≤ 2^(j-1) := Nat.one_le_pow _ _ (by norm_num)
          omega
        have hle : ‖vaughanAlpha U r j k‖ ≤ (j : ℝ) * Real.log 2 :=
          ((vaughanAlpha_norm_le_oneConv U r j k).trans
            (oneConvTruncMangoldtAbove_norm_le_log U hk1)).trans
            (log_le_j_mul_log2 j k hk.2 hk1)
        have hnn : 0 ≤ ‖vaughanAlpha U r j k‖ := norm_nonneg _
        nlinarith [sq_nonneg ((j : ℝ) * Real.log 2 - ‖vaughanAlpha U r j k‖),
          mul_nonneg hnn hnn]
    _ = (Finset.Ioc (2^(j-1)) (2^j)).card • (((j : ℝ) * Real.log 2)^2) :=
        (Finset.sum_const _)
    _ = (2:ℝ)^(j-1) * ((j : ℝ) * Real.log 2)^2 := by
        rw [card_dyadic_block j hj, nsmul_eq_mul]
        push_cast
        ring

/-- **The `β` norm factorization** — `‖β_j(ℓ)‖ ≤ 1`: the Möbius factor is
bounded by `1` and the indicators factor out at cost at most `1`. -/
theorem vaughanBeta_norm_le_one (V : ℝ) (r x j ℓ : ℕ) :
    ‖vaughanBeta V r x j ℓ‖ ≤ 1 := by
  unfold vaughanBeta
  rw [norm_mul, norm_mul]
  have hm : ‖truncMoebiusAbove V ℓ‖ ≤ 1 := norm_truncMoebiusAbove_le_one V ℓ
  have hb : ‖(if ℓ ≤ x / 2^(j-1) then (1:ℂ) else 0)‖ ≤ 1 := by
    split_ifs <;> simp [norm_one, norm_zero]
  have hc : ‖coprimeInd r ℓ‖ ≤ 1 := coprimeInd_norm_le_one r ℓ
  have hmn : 0 ≤ ‖truncMoebiusAbove V ℓ‖ := norm_nonneg _
  have hbn : 0 ≤ ‖(if ℓ ≤ x / 2^(j-1) then (1:ℂ) else 0)‖ := norm_nonneg _
  have hCn : 0 ≤ ‖coprimeInd r ℓ‖ := norm_nonneg _
  have hBC : ‖(if ℓ ≤ x / 2^(j-1) then (1:ℂ) else 0)‖ * ‖coprimeInd r ℓ‖ ≤ 1 := by
    have hstep := mul_le_mul hb hc hCn zero_le_one
    rwa [one_mul] at hstep
  calc ‖truncMoebiusAbove V ℓ‖ * ‖if ℓ ≤ x / 2^(j-1) then (1:ℂ) else 0‖ * ‖coprimeInd r ℓ‖
      = ‖truncMoebiusAbove V ℓ‖ *
          (‖if ℓ ≤ x / 2^(j-1) then (1:ℂ) else 0‖ * ‖coprimeInd r ℓ‖) := by
        ring
    _ ≤ ‖truncMoebiusAbove V ℓ‖ * 1 :=
        mul_le_mul_of_nonneg_left hBC hmn
    _ = ‖truncMoebiusAbove V ℓ‖ := mul_one _
    _ ≤ 1 := hm

/-- **WS3.4 — the `β` `ℓ²` bound** — with `N = x / 2^{j-1}`:

`Σ_{ℓ ∈ [1, N]} ‖β_j(ℓ)‖² ≤ N`,

since every term is at most `1` in squared norm and the range carries
exactly `N` integers. -/
theorem vaughanBeta_sum_norm_sq_le (V : ℝ) (r x j : ℕ) :
    ∑ ℓ ∈ Finset.Icc 1 (x / 2^(j-1)), ‖vaughanBeta V r x j ℓ‖^2 ≤
      ((x / 2^(j-1) : ℕ) : ℝ) := by
  calc ∑ ℓ ∈ Finset.Icc 1 (x / 2^(j-1)), ‖vaughanBeta V r x j ℓ‖^2
      ≤ ∑ ℓ ∈ Finset.Icc 1 (x / 2^(j-1)), (1:ℝ) := by
        apply Finset.sum_le_sum
        intro ℓ hℓ
        have hle : ‖vaughanBeta V r x j ℓ‖ ≤ 1 := vaughanBeta_norm_le_one V r x j ℓ
        have hnn : 0 ≤ ‖vaughanBeta V r x j ℓ‖ := norm_nonneg _
        nlinarith [sq_nonneg (1 - ‖vaughanBeta V r x j ℓ‖), mul_nonneg hnn hnn]
    _ = (Finset.Icc 1 (x / 2^(j-1))).card • (1:ℝ) := (Finset.sum_const _)
    _ = ((x / 2^(j-1) : ℕ) : ℝ) := by
        rw [nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel]

end NormSupport

section WindowedComparison

/-! ## The windowed comparison and the decomposition inside the maximum

The bridge from the dyadic decomposition to the type-II engine's object:
the coprimality restriction inside `restrictedTwistedSum` matches
`coprimeInd` exactly, the windowed maximum `max_{√x≤y≤x}` is bounded by
the full maximum `max_{y≤x}` (the direction the corollary consumes), and
the decomposition distributes inside the maximum at the cost of the sum
over blocks — max of a sum ≤ sum of maxes, exact finite algebra. -/

theorem restrictedTwistedSum_eq_plain (q y : ℕ) (c : ℕ → ℂ) (χ : DirichletCharacter ℂ q) (r : ℕ) :
    restrictedTwistedSum q y c χ r =
      ∑ n ∈ Finset.range (y + 1),
        (c n * coprimeInd r n) * χ (n : ZMod q) := by
  unfold restrictedTwistedSum coprimeInd
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hcop : Nat.Coprime n r <;> simp [hcop]

theorem nnreal_coe_sup' (s : Finset ℕ) (hs : s.Nonempty) (f : ℕ → ℝ≥0) :
    ((s.sup' hs f : ℝ≥0) : ℝ) = s.sup' hs (fun y => (f y : ℝ)) := by
  have gsup : ∀ x y : ℝ≥0, ((x ⊔ y : ℝ≥0) : ℝ) = (x : ℝ) ⊔ (y : ℝ) := by
    intro x y
    rcases le_total x y with h | h
    · rw [sup_eq_right.mpr h]
      have h' : (x : ℝ) ≤ (y : ℝ) := by exact_mod_cast h
      rw [sup_eq_right.mpr h']
    · rw [sup_eq_left.mpr h]
      have h' : (y : ℝ) ≤ (x : ℝ) := by exact_mod_cast h
      rw [sup_eq_left.mpr h']
  exact Finset.apply_sup'_eq_sup'_comp hs (fun v : ℝ≥0 => (v : ℝ)) gsup

theorem windowedMaxRestricted_le_maxTruncated (q x : ℕ) (c : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) (r : ℕ) :
    windowedMaxRestricted q x c χ r ≤
      maxTruncatedCharSum q x (fun n => c n * coprimeInd r n) χ := by
  have key : ∀ y ∈ (Finset.range (x + 1)).filter (fun y : ℕ => Real.sqrt (x : ℝ) ≤ (y : ℝ)),
      ‖restrictedTwistedSum q y c χ r‖ ≤
        maxTruncatedCharSum q x (fun n => c n * coprimeInd r n) χ := by
    intro y hy
    have hyr : y ∈ Finset.range (x + 1) := (Finset.mem_filter.mp hy).1
    rw [restrictedTwistedSum_eq_plain]
    unfold maxTruncatedCharSum
    exact Finset.le_sup' (f := fun y' => ‖∑ n ∈ Finset.range (y' + 1),
        ((fun m => c m * coprimeInd r m) n) * χ (n : ZMod q)‖) hyr
  have hnn : 0 ≤ maxTruncatedCharSum q x (fun n => c n * coprimeInd r n) χ := by
    unfold maxTruncatedCharSum
    have h0 : (0:ℝ) ≤ ‖∑ n ∈ Finset.range (0 + 1),
        ((fun m => c m * coprimeInd r m) n) * χ (n : ZMod q)‖ := norm_nonneg _
    exact h0.trans (Finset.le_sup' (f := fun y' => ‖∑ n ∈ Finset.range (y' + 1),
        ((fun m => c m * coprimeInd r m) n) * χ (n : ZMod q)‖)
      (Finset.mem_range.mpr (Nat.succ_pos x)))
  unfold windowedMaxRestricted
  rcases ((Finset.range (x + 1)).filter
      (fun y : ℕ => Real.sqrt (x : ℝ) ≤ (y : ℝ))).eq_empty_or_nonempty with hempty | hnemp
  · rw [hempty, Finset.sup_empty]
    change ((⊥ : ℝ≥0) : ℝ) ≤ _
    rw [show ((⊥ : ℝ≥0) : ℝ) = 0 from rfl]
    exact hnn
  · rw [← Finset.sup'_eq_sup hnemp, nnreal_coe_sup' _ hnemp]
    apply Finset.sup'_le
    intro y hy
    rw [coe_nnnorm]
    exact key y hy

theorem lambdaFlat_apply_zero (U V : ℝ) : lambdaFlat U V 0 = 0 := by
  unfold lambdaFlat
  rw [Nat.divisors_zero, Finset.sum_empty]

theorem dirichletConvC_apply_zero' (f g : ℕ → ℂ) : dirichletConvC f g 0 = 0 := by
  unfold dirichletConvC
  rw [Nat.divisors_zero, Finset.sum_empty]

-- the per-y twisted sum equality, full range including n = 0
theorem twistedSum_eq_sum_conv (q x y : ℕ) (U V : ℝ) (r : ℕ) (χ : DirichletCharacter ℂ q)
    (hx : 1 ≤ x) (hy : y ≤ x) :
    ∑ n ∈ Finset.range (y + 1), (lambdaFlat U V n * coprimeInd r n) * χ (n : ZMod q) =
      ∑ j ∈ Finset.Icc 1 (Nat.log 2 x + 1),
        ∑ n ∈ Finset.range (y + 1),
          dirichletConvC (vaughanAlpha U r j) (vaughanBeta V r x j) n * χ (n : ZMod q) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  have hny : n ≤ y := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have hnx : n ≤ x := hny.trans hy
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0
    rw [lambdaFlat_apply_zero]
    simp only [zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    rw [dirichletConvC_apply_zero']
    exact zero_mul _
  · have hdecomp := lambdaFlat_dyadic_decomposition U V r x n hx hnpos hnx
    rw [hdecomp, Finset.sum_mul]

theorem maxTruncated_decomposition_le (q x : ℕ) (U V : ℝ) (r : ℕ)
    (χ : DirichletCharacter ℂ q) (hx : 1 ≤ x) :
    maxTruncatedCharSum q x (fun n => lambdaFlat U V n * coprimeInd r n) χ ≤
      ∑ j ∈ Finset.Icc 1 (Nat.log 2 x + 1),
        maxTruncatedCharSum q x (dirichletConvC (vaughanAlpha U r j) (vaughanBeta V r x j)) χ := by
  unfold maxTruncatedCharSum
  apply Finset.sup'_le
  intro y hy
  have hyx : y ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
  have heq := twistedSum_eq_sum_conv q x y U V r χ hx hyx
  calc ‖∑ n ∈ Finset.range (y + 1), ((fun m => lambdaFlat U V m * coprimeInd r m) n) * χ (n : ZMod q)‖
      = ‖∑ j ∈ Finset.Icc 1 (Nat.log 2 x + 1), ∑ n ∈ Finset.range (y + 1),
          dirichletConvC (vaughanAlpha U r j) (vaughanBeta V r x j) n * χ (n : ZMod q)‖ := by
        rw [heq]
    _ ≤ ∑ j ∈ Finset.Icc 1 (Nat.log 2 x + 1), ‖∑ n ∈ Finset.range (y + 1),
          dirichletConvC (vaughanAlpha U r j) (vaughanBeta V r x j) n * χ (n : ZMod q)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.Icc 1 (Nat.log 2 x + 1),
          (Finset.range (x + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos x)⟩
            (fun y' => ‖∑ n ∈ Finset.range (y' + 1),
              dirichletConvC (vaughanAlpha U r j) (vaughanBeta V r x j) n * χ (n : ZMod q)‖) := by
        apply Finset.sum_le_sum
        intro j hj
        exact Finset.le_sup' (f := fun y' => ‖∑ n ∈ Finset.range (y' + 1),
            dirichletConvC (vaughanAlpha U r j) (vaughanBeta V r x j) n * χ (n : ZMod q)‖) hy

end WindowedComparison

end Vaughan

end

end PsiQ2
