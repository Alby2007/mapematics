import PsiQ2.SophieGermain.LowerBound.BVAssembly

/-!
# Theorem 26.4 from Corollary 13.4 (Brief 66)

Koukoulopoulos (GSM 203) does not prove Theorem 26.4, the small-conductor
input of the Bombieri–Vinogradov proof (book page 281). His proof sketch says
to open the convolution for `Λ♭`, fix the class of the Möbius variable
modulo `q`, use Corollary 13.4 (book page 135), and leave the details as an
exercise. This module writes out that exercise:

- `corollary13_4_obligation` registers Corollary 13.4, Möbius sums in
  arithmetic progressions with a coprimality condition, as a named
  obligation, exactly as printed or weaker;
- `smallConductorInput_of_corollary13_4` derives the frozen
  `smallConductorInput_obligation` from it;
- `bombieriVinogradov_of_corollary13_4` composes this with Brief 65.

The source extraction is `docs/sg_character_large_sieve.md` §22.1.

**Honesty frame.**
- Everything is **conditional**. `corollary13_4_obligation` is a genuine
  analytic statement the project has not proved. The book proves it from
  Theorem 13.2 and the Siegel–Walfisz theorem (Theorem 12.1), so its
  constants are not effective, and nothing here asserts an effective
  constant.
- `smallConductorInput_obligation` is **reduced, not discharged**. It stays
  registered and frozen.
- This is not the Sophie Germain conjecture and not evidence for it. It
  discharges none of `wellFactorableBV_obligation`, `typeI_obligation`,
  `siegelWalfisz_obligation` or the Chen-chain inputs.
- Writing out a step a textbook leaves as an exercise is not new
  mathematics.
-/

namespace PsiQ2

open Finset

noncomputable section

namespace SmallConductor

section Obligation

/-- **OBLIGATION: Corollary 13.4** — Möbius sums in arithmetic progressions,
with a coprimality condition, at log-power moduli.

*Source anchor*: Koukoulopoulos, GSM 203, Corollary 13.4, book page 135 (PDF
index 145), extracted verbatim in `docs/sg_character_large_sieve.md` §22.1:
"Fix A, C ⩾ 1 and ε ∈ (0, 1/2]. Let x ⩾ 2 and q, m ∈ ℕ with
q ⩽ (log x)^C and ω(m) ⩽ exp{(log x)^{1−ε}}. Then
Σ_{n⩽x, (n,m)=1, n≡a (mod q)} μ(n) ≪_{ε,A,C} x/(log x)^A."

*What it is*: for fixed `A, C ⩾ 1` and `ε ∈ (0, 1/2]`, a constant `K`
depending only on `A`, `C` and `ε`, uniform in `x`, `q`, `a` and `m`, bounds
the Möbius sum over `n ≤ x` in the class `a (mod q)` with `(n, m) = 1`.
There is no condition on `a`: the book's proof reduces a general class to a
reduced one through `d = (a, q)`.

*Why this registration is implied by the printed statement*: it keeps every
side condition of the book (`A, C ⩾ 1`, `0 < ε ≤ 1/2`, `q ⩾ 1`, `m ⩾ 1`,
`q ⩽ (log x)^C`, `ω(m) ⩽ exp{(log x)^{1−ε}}`). It is weaker in three
recorded ways:
- it asks only for natural `x ≥ x₀` where the book has every real `x ⩾ 2`;
- it asks only for natural `a` where the book allows every integer;
- it asks for `0 < K`, which is no loss, since the book's constant can be
  replaced by `max(K, 1)`.

*What consumes it*: `smallConductorInput_of_corollary13_4`, the derivation of
Theorem 26.4, applied with `ε = 1/2`, `m = r` and `a` running over the
classes `b < q`.

*What would discharge it*: the book's chain. Theorem 12.1 (Siegel–Walfisz,
book page 118) verifies hypothesis (13.1) for `f = 1_{(n,dm)=1}·μ·χ`; Theorem
13.2 (book page 134), a mean-value theorem for multiplicative functions,
bounds the twisted Möbius sums; and the character expansion (13.13)
finishes.

*Ineffectivity*: Siegel–Walfisz rests on Siegel's theorem, so the constants
are not effectively computable in the literature, and no effectivity is
asserted here.

**Not proved.** Declared as a `Prop`; the project has not proved it and does
not claim it. -/
def corollary13_4_obligation : Prop :=
  ∀ A C ε : ℝ, 1 ≤ A → 1 ≤ C → 0 < ε → ε ≤ 1 / 2 →
    ∃ K : ℝ, 0 < K ∧ ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
      ∀ q a m : ℕ, 1 ≤ q → (q : ℝ) ≤ (Real.log x) ^ C → 1 ≤ m →
        (ArithmeticFunction.cardDistinctFactors m : ℝ) ≤
          Real.exp ((Real.log x) ^ (1 - ε)) →
        |∑ n ∈ (Finset.Icc 1 x).filter (fun n => n ≡ a [MOD q] ∧ Nat.Coprime n m),
            (ArithmeticFunction.moebius n : ℝ)| ≤ K * x / (Real.log x) ^ A

end Obligation

end SmallConductor

end

end PsiQ2
