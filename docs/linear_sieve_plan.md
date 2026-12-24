# The linear sieve: the plan (Brief 77 onward)

**Status (Brief 82): complete.** `linearSieve_obligation` is **proved**
(`linearSieve_proved`); see "Status: complete (Brief 82)" below. The rest of this
paragraph is the Brief 77 record. *Status (Brief 77):* `linearSieve_obligation` was
**open**. Brief 77 formalised
Rosser's weights and their sandwich property, unconditionally, and wrote the
blueprint. The full blueprint, with the sources and their pages, is §34.2 of
`docs/sg_character_large_sieve.md`. The sources are in §34.1.

The linear sieve is classical (Rosser, Iwaniec, Jurkat–Richert). Formalising it
is not new mathematics. Proving `linearSieve_obligation` would leave Chen's
argument for `2p + 1` resting on `siegelWalfisz_obligation` alone. That is still
a conditional result, and it is not evidence toward the Sophie Germain
conjecture.

## Route

Rosser's weights at β = 2 lead to the main-term identity
`G± = V ± Σ T_n`. The `T_n` are bounded by the functions `f_n`, by induction,
with a `(1 + ε)` dimension condition. `F = 1 + Σ_odd f_n` and
`f = 1 − Σ_even f_n` are then identified with the registered closed forms
`2e^γ·sieveF0` and `2e^γ·sieveSmallF0`. Finally the small primes are removed,
the level is adjusted, and (Ax3) controls the remainder.

- The fundamental lemma (Brief 72) is not used on this route.
- No prime number theorem is used. The constant `2e^γ` comes from an adjoint
  function and mathlib's integral formula for γ. This is a derivation on paper
  (§34.2, node C5), not a citation.

## Status: complete (Brief 82)

The programme is complete. `linearSieve_obligation` is proved as registered
(`linearSieve_proved`, `LinearSieveProof.lean`, no premises), and the `P₂` endpoint for
`2p + 1` assumes `siegelWalfisz_obligation` alone
(`exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz`). Siegel–Walfisz is not
proved here and is ineffective. The result is known; this is a formalisation. Details:
§39 of `docs/sg_character_large_sieve.md`.

## Brief sequence

| Brief | Deliverable (endpoint) | Blueprint nodes | Size (lines) | Main risk |
|---|---|---|---|---|
| 77 (done) | Rosser's weights; the sandwich; `|λ±| ⩽ 1`; the support; the reduction to `G±` | A1–A6 | ~900 | none left |
| 78 | `h`, `H`; the `f_n` with support and continuity; `H(s) ⩽ 0.9607·s·h(s)`; `f_n ⩽ 2e²κ^{n−1}h` | B1–B6 | 1500–2500 | the numerics of B5; the recursive definition (B2) |
| 79 | `𝔽`, `𝕗` as series; continuity; the integral system; the limits; `𝕗(2) = 0` | C1–C4 | 1500–2500 | termwise integration of the series (C2) — **done in Brief 79** (`LinearSieveFF.lean`, 631 lines; §36) |
| 80 | `A = 2e^γ`; `𝔽 = 2e^γ·sieveF0` on `[1, 5]` and `𝕗 = 2e^γ·sieveSmallF0` on `[2, 6]` | C5–C6 | 2000–3000 | the parametric improper integral `q` (C5) — **done in Brief 80** (`LinearSieveConst.lean`, 894 lines; §37) |
| 81 | The main-term identity; `T_1`; partial summation (N Lemma 9.8); the `T_n` induction for `ε ⩽ 1/150`; `G⁺ ⩽ V(𝔽 + Cε)` and `G⁻ ⩾ V(𝕗 − Cε)` | D1–D5 | 2000–3000 | the Stieltjes step (D3); the case analysis (D4) — **done in Brief 81** (`LinearSieveMain.lean`, 1542 lines; §38), with the explicit constant **`C = 29600`** for Brief 82 (`rosserG_upper_le`, `rosserG_lower_ge`: valid for `0 ⩽ ε ⩽ 1/150` under the dimension condition `V(u) ⩽ (1 + ε)(log v/log u)V(v)` for all `1 < u ⩽ v`, with `V(u) = ∏_{p<u}`) |
| 82 | Removing the small primes; the level; the endpoints; **`linearSieve_proved : linearSieve_obligation`** | E1–E4 | 1500–2500 | the `x`-family bookkeeping at the endpoints `u = 1, 2` (E3) — **done in Brief 82** (`LinearSieveProof.lean`, 1033 lines; §39) |

Briefs 78–80 (the analysis) and Brief 81 (the combinatorics and partial
summation) are independent of each other. They meet only in Brief 82. If one
stalls, the others can still be frozen as unconditional intermediate results.

## Correction (Brief 78)

The single-ratio simplification of D4 needs `κ + (4e/3 + κ)ε < 1` with
`κ = 0.9607`, that is `ε < 1/116.67`. The plan first said `ε ⩽ 1/100`, where the
ratio is `1.00655` and `Σ τ_n` diverges. The admissible range is now
`ε ⩽ 1/150` (ratio `0.99127`). Stage E removes enough small primes to reach any
fixed `ε > 0`, so nothing else changes. The same paragraph of §34.2 also
misstated `2e²/(1 − κ)` as below `51`; it is `376.0…`. Details: §35.1 of
`docs/sg_character_large_sieve.md`.

## Honesty frame for each brief

- **78–81** prove unconditional statements: properties of explicit functions,
  and sieve inequalities under explicitly stated hypotheses on `δ`. No
  obligation changes status.
- **82** marks `linearSieve_obligation` **proved** (done). The Chen endpoint now
  assumes `siegelWalfisz_obligation` alone, which is not proved here and is
  ineffective.
- Any step that Brief 82 cannot close is recorded as an exact remaining gap. A
  new hypothesis is never added to a headline theorem.

## Risks and splits

These are in §34.2, "Risks". The two most likely to need a split brief are B5
(numerical integration bounds) and C5 (the constant `2e^γ`). If C5 stalls, the
fallback is to freeze `A·e^{−γ} = 2` as the target of a dedicated brief. That
fallback adds no hypothesis.
