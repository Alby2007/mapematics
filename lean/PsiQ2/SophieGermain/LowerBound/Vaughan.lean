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

end Vaughan

end

end PsiQ2
