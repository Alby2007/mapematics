# Brief 17: independent scoring results

Reviewer audit of commit `6e07025` (tag `brief-17`, verified on origin) and the
preparation commit `ea6e45f`, 2026-12-18. Scored against
`holdout/brief-17-expectations.md`. The reviewer did not rebuild the Lean
project; the audit reads every statement and hypothesis in the source.

## Verdict: strong pass, one hypothesis to tighten

Devin beat the holdout prediction: stage 3 (predicted 50/50) is fully proved,
including the coset-conjugacy step. `main_conditional` is a blueprint, as
predicted.

| Holdout item | Predicted | Result |
|---|---|---|
| Stage 1 + sanity values | done | done; `psiC` is a divisor sum linked to real cyclic groups by `psi_of_cyclic` and `psiC_eq_zmod` |
| C1, C2 | done | done |
| C3 `psiC_lower` | done or partial | done (telescoping via min'/max' of primeFactors) |
| C4, C5, C6 | done | done; C5 needed an extra `Odd s` hypothesis (see below) |
| C7 `small_index` | done if C3 | done, plus a natural-index bridge |
| S1 | done | done |
| S2 coset conjugacy | 50/50 | **done** (`isConj_mul_of_fixedPointFree`) |
| S4 full identity | partial | **done** (`psi_eq_of_prime_power_complement`), internal form |
| T-Step2 | done | done, slightly more general (r need not be the largest prime; correct, the argument never uses it) |
| T-Step4a | done | done |
| main_conditional | blueprint | blueprint, with an accurate list of the 7 remaining assembly steps |

## Failure-mode checklist

| # | Failure mode | Finding |
|---|---|---|
| 1 | ℕ division in statements | none; all ratios in ℚ |
| 2 | psiC 0 silently used | explicit `psiC_zero`, documented convention |
| 3 | hypothesis stronger than source | **`Lemma24Statement` assumes only `r ≠ 2`; the source (HLM 1905.12291 Lemma 2.4, read in the LaTeX) requires p an odd prime.** Brute-force check of the encoded statement for r ≤ 40 (composite r included), α ∈ {2,3}, |y| ≤ 24, all admissible k: no counterexample. So probably harmless, but it must be tightened to `r.Prime` before the hypothesis is relied on. `AAIStatement`, `Thm9Statement`, `Thm31Statement` checked against their sources/quotes: not stronger (Thm31 weakens K ≤ X to F cyclic, which is safe). Trivial-group and p-group edge cases of Thm31Statement are satisfiable. |
| 4 | conditional result called "proved" | none |
| 5 | identity only for external SemidirectProduct | no; internal subgroup form |
| 6 | weaker lemma under draft's name | no; z_bound is *stronger-hypothesis* (needs `Odd s`), and Devin flagged it |
| 7 | native_decide | none; `decide` used only for four small `psiC` values |
| 8 | reviewer files | committed unchanged in `ea6e45f` (draft and 16e scoring byte-identical to reviewer copies) |

## Finding that improves the draft

`z_bound` is false without oddness: s = 18, d = 9 gives ψ(C9)/ψ(C18) = 1/3.
The draft's argument silently skipped ℓ = 2. It is fine in context (|F| is
odd), but the draft now says so explicitly. Credit: Lean formalisation.

## Remaining for Brief 18

1. Tighten `Lemma24Statement` to `r.Prime` (and keep `r ≠ 2`).
2. Assemble `main_conditional` (Devin's 7 listed steps), by strong induction on
   `Fintype.card G`.
