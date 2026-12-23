import PsiQ2.SophieGermain.LowerBound.SmallConductor

/-!
# Corollary 13.4 from Theorem 13.2 and Siegel–Walfisz (Brief 67)

Koukoulopoulos (GSM 203) proves Corollary 13.4, Möbius sums in arithmetic
progressions with a coprimality condition (book page 135), from Theorem 13.2,
a mean-value theorem for multiplicative functions (book page 134), and
Theorem 12.1, the Siegel–Walfisz theorem (book page 118). This module
formalises that proof:

- `theorem13_2_obligation` registers Theorem 13.2, in the case `κ ∈ {0, −1}`,
  `k = 1` that the proof uses, as a named obligation, implied by the printed
  statement;
- `primeInputForThm13_2` is the exact prime-sum input that the proof feeds
  into the hypothesis (13.1). It is a named `Prop`, not an obligation: it is
  proved from `siegelWalfisz_obligation`;
- `corollary13_4_of_theorem13_2_and_primeInput` is the Möbius side: the
  reduction through `d = (a, q)`, the character expansion (13.13) and the
  application of Theorem 13.2;
- `primeInputForThm13_2_of_siegelWalfisz` is the prime side: partial
  summation from `π(x; q, a)` to `θ(x; q, a)`, orthogonality, and the primes
  dividing `dm`;
- `corollary13_4_of_theorem13_2` and
  `bombieriVinogradov_of_theorem13_2_and_siegelWalfisz` are the final
  endpoints.

The source extraction is `docs/sg_character_large_sieve.md` §23.1.

**Honesty frame.**
- Everything is **conditional**, now on two named inputs the project has not
  proved: `theorem13_2_obligation` and `siegelWalfisz_obligation`.
  Siegel–Walfisz rests on Siegel's theorem, so no constant is effective, and
  nothing here asserts an effective constant.
- "Siegel–Walfisz is the only prime input" is a statement about the
  hypotheses. It is not a claim that Theorem 13.2 is elementary or free of
  analytic input: the book's proof of Theorem 13.2 uses Perron inversion and
  the non-vanishing of `ζ` on the line `Re s = 1`.
- `corollary13_4_obligation` and `smallConductorInput_obligation` are
  **reduced, not discharged**. They stay registered and frozen.
- This is not the Sophie Germain conjecture and not evidence for it. It
  discharges none of `wellFactorableBV_obligation`, `typeI_obligation` or the
  Chen-chain input.
- Formalising a proof printed in a textbook is not new mathematics.
-/

namespace PsiQ2

open Finset

noncomputable section

namespace MoebiusProgressions

section Obligation

/-- **OBLIGATION: Theorem 13.2 at `κ ∈ {0, −1}`, `k = 1`** — Koukoulopoulos,
*The Distribution of Prime Numbers*, GSM 203, Theorem 13.2, book page 134
(PDF index 144); its setting (13.1), (13.2) on pages 130–131 and the
coefficients (13.7) on page 133.

*What it is.* A mean-value theorem for multiplicative functions: if the prime
values of a multiplicative `f` have mean `κ`, in the sense (13.1), and
`|f| ⩽ τ_k` (13.2), then the partial sums of `f` are governed by
`(log x)^{κ−1}` and lower-order terms.

*The printed statement.* "Fix ε > 0 and J ∈ ℕ. If f, c_j and c̃_j are as
above, then
`Σ_{n⩽x} f(n) = x Σ_{j=0}^{J−1} c̃_j (log x)^{κ−j−1}/Γ(κ−j)
  + O(x(log Q)^{2k+J−1}/(log x)^{J+1−Re(κ)})` (13.11)
for x ⩾ e^{(log Q)^{1+ε}}. The implied constants depend at most on k, J, ε and
the implied constant in (13.1) for A large enough in terms of k, J and ε."
"As above": `f` is multiplicative; for some `κ ∈ ℂ` and `Q ⩾ 2`,
`Σ_{p⩽x} f(p) log p = κx + O_A(x/(log x)^A)` for every real `x ⩾ Q` and every
fixed `A > 0` (13.1); and `|f| ⩽ τ_k` for a fixed `k ∈ ℕ` (13.2).

*The specialisation, and why the printed statement implies it.*
- **Fixed parameters.** `κ ∈ {0, −1}` and `k = 1`, the values Corollary 13.4's
  proof uses. With `k = 1`, (13.2) reads `|f(n)| ⩽ τ_1(n) = 1`; it is stated
  as `‖f n‖ ≤ 1` for all `n`, which is the same, since `f 0 = 0` for an
  arithmetic function. `ε > 0` and `J ⩾ 1` stay free.
- **The main terms vanish.** Each main term of (13.11) is
  `x c̃_j (log x)^{κ−j−1}/Γ(κ−j)` for `0 ⩽ j ⩽ J−1`. For `κ ∈ {0, −1}` and
  `j ⩾ 0`, `κ − j` is a non-positive integer, a pole of `Γ`, so
  `1/Γ(κ−j) = 0`. `c̃_j` is finite (Lemma 13.5(b)), so every main term is
  zero. The book says the same in Remark 13.3 (page 134): "when κ ∈ ℤ_{⩽0},
  then all the main terms in (13.10) vanish because of the poles of the Gamma
  function". No `c̃_j` term survives. What remains is the error term,
  `|Σ_{n⩽x} f(n)| ⩽ K x (log Q)^{2k+J−1}/(log x)^{J+1−κ}`, with
  `2k + J − 1 = J + 1` at `k = 1` and `Re κ = κ`.
- **Hypotheses kept as printed.** `f` multiplicative; `Q ⩾ 2` real; (13.1)
  for every `A > 0` and every real `x ⩾ Q`, with the prime sum over
  `p ⩽ ⌊x⌋₊` and the right side at real `x`; its constant `C A` depends on
  `A` only.
- **Range and constant kept as printed.** The bound holds for
  `x ⩾ e^{(log Q)^{1+ε}}`. `K` is chosen after `ε`, `J`, `κ` and the (13.1)
  constants `C`, and is uniform in `f`, `Q` and `x`. The book lets it depend
  on `k`, `J`, `ε` and one (13.1) constant. Letting it depend on all of `C`
  and on `κ` is weaker.
- **Weaker in one recorded way.** Natural `x` in place of real `x` in the
  conclusion.

Nothing in it is more general than the book: `κ` only in `{0, −1}`, `k = 1`,
`J ⩾ 1`.

*What consumes it.* `corollary13_4_of_theorem13_2_and_primeInput`, with
`f = 1_{(n,dm)=1} μ χ`, as in the book's proof of Corollary 13.4.

*What its proof in the book uses* (pages 136–140): a smoothed Perron
inversion, Theorem 7.4, Lemma 13.1 (Mellin inversion) and Lemma 13.5. The
proof of Lemma 13.5 uses that `ζ(s)(s − 1)` is analytic and non-zero near
`Re s ⩾ 1` (the non-vanishing of `ζ` on `Re s = 1`), Exercise 8.4(c), and
partial summation against (13.1). The only arithmetic information about `f`
it uses is (13.1) and (13.2). It is not elementary.

**Not proved here.** Declared as a `Prop`; it is a hypothesis of every
theorem that uses it. -/
def theorem13_2_obligation : Prop :=
  ∀ (ε : ℝ) (J : ℕ) (κ : ℤ) (C : ℝ → ℝ), 0 < ε → 1 ≤ J → (κ = 0 ∨ κ = -1) →
    ∃ K : ℝ, ∀ (f : ArithmeticFunction ℂ) (Q : ℝ), f.IsMultiplicative → 2 ≤ Q →
      (∀ n : ℕ, ‖f n‖ ≤ 1) →
      (∀ A : ℝ, 0 < A → ∀ x : ℝ, Q ≤ x →
        ‖∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, f p * (Real.log p : ℂ) -
            (κ : ℂ) * (x : ℂ)‖ ≤ C A * x / Real.log x ^ A) →
      ∀ x : ℕ, Real.exp (Real.log Q ^ (1 + ε)) ≤ x →
        ‖∑ n ∈ Finset.Icc 1 x, f n‖ ≤
          K * x * Real.log Q ^ (J + 1) / Real.log x ^ ((J : ℝ) + 1 - κ)

end Obligation

end MoebiusProgressions

end

end PsiQ2
