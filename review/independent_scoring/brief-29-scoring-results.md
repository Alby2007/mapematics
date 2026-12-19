# Brief 29: independent scoring results

Scored 2026-12-19 against `holdout/brief-29-expectations.md`.
Tag `brief-29` = `12a086186983c7be8b9d05b93918a824bf15c842` (= master). `brief-28` = `ba10da9`, unmoved.

## What I checked myself

- Fresh fetch and checkout. History is linear from brief-28.
- Lean diff: 14 files, +77052, **0 deletions**.
- Independent rebuild: `lake build PsiQ2 PsiQ2.Blueprint` succeeded (8274 jobs). `check.sh` passes, with eight fingerprint baselines.
- Forbidden-token grep outside Blueprint: nothing.
- `SGDyadic` appears only in `SophieGermain/ConditionalDensity.lean` (and the audit file).
- `#check` and `#print` by me: the class theorem, the mod-15 version, `eventually_NT_of_sgDyadic`, `sgSingularProduct` (= ∏' over odd primes of 1 − 1/(p − 1)², which is correct), `truncatedSelbergDenominator` and `piSG_le_truncated_optimal_crude_error`. `#print axioms` gives the standard three.
- Paper at the tag is the reviewer's version (T0).

## Endpoints as built

- `sgInfinite_of_NT_infinitely_often_in_class`: {q prime, NT q, 3 ∣ 2q + 1, 4q + 1 not prime} infinite ⟹ SGInfinite. This is "infinitely often", not "for all q in the class", as required (failure mode 5 avoided). The mod-15 corollary is present.
- `eventually_NT_of_sgDyadic : SGDyadic → ∀ᶠ q, NT q`. SGDyadic compares real-cast counts, so there is no natural-number subtraction issue.
- Admissibility: the bad-residue counts (1 at 2, 2 at odd primes), local densities, and positivity of the singular product.
- Sieve (finite, unconditional): `piSG x ≤ z + 1 + x / D(x, z, R) + R⁸` for every x, z and R ≥ 1, where D is the truncated Selberg denominator. Pointwise |rem d| ≤ 2^{ω(d)}, |λ²_d| ≤ 4^{ω(d)}, error sum ≤ R⁸ (consistent with 8^{ω(d)} ≤ d³ for d ≤ R²).

## Scores

| Item | Prediction | Result |
|---|---|---|
| T0 | done | Done |
| T1 definitions, re-export, class version | done | Done |
| T1 SGDyadic → eventually NT | done | Done |
| T2 admissibility | done; product maybe | Done, including product positivity |
| T3 M1 Mertens | done, medium | **Partial**: only the Abel-summation identity; no Mertens estimate |
| T3 M2 sieve set-up | done, medium | Done (CRT root counts, ν, sifted-sum identity) |
| T3 M3 main term | ~50% | Partial: the optimal-weight algebra is done (main sum = 1/D, |λ| ≤ 1); the lower bound D ≫ log²R is missing |
| T3 M4 error term | ~50% | Done in crude form (≤ R⁸), which is enough for x/log²x with R = x^{1/9} |
| T3 M5 piSG bound | ~35% | Not landed |
| T3 M6 summability | ~30% | Not landed |
| T4 notebook | done | Done (not reviewed line by line yet) |
| T5 data | ratio ≈ 1.0 | piSG(10¹⁰) = 26,569,515; ratio to the Hardy–Littlewood integral ≈ 0.966. Largest gap 6798 |

What remains for M5 and M6 is one analytic estimate: D(x, z, R) ≥ c·(log R)² for z ≥ R, from g(l) ≥ 2^{ω(l)}/l and Σ_{l ≤ R, odd squarefree} 2^{ω(l)}/l ≫ log²R. Then choose R = x^{1/9}, z = R, and do partial summation.

## Issue to fix: third-party code licence

`SophieGermain/SelbergOptimal.lean` says its finite algebra is "adapted from the Apache-2.0 licensed `MathlibNt/SieveTheory/Selberg/TruncatedOptimalWeights.lean` file in the public `Goldbach-Proofs/goldbach-proofs` repository". The repository itself is MIT-licensed. Apache-2.0 code can be included, but Apache 2.0 §4 requires:

- a copy of the Apache 2.0 licence to accompany it;
- the original copyright and attribution notices kept;
- modified files to carry a prominent notice of changes;
- any NOTICE file from the source to be reproduced.

At present there is only a prose attribution in the docstring. I could not fetch the source repository to confirm its licence or NOTICE file. **Required in the next brief's T0:** add `LICENSES/Apache-2.0.txt` (or `THIRD_PARTY_NOTICES.md` with the full text), record the source repository URL and commit, add an SPDX line and a "modified by" note to the file, and reproduce any upstream NOTICE. Alternatively, rewrite the file from scratch. Also add a standing rule: no external code without the licence check being recorded in the report.

## Failure modes

1. SGDyadic outside Conditional* or as an axiom: no.
2. "Progress toward Sophie Germain" wording: not seen in the report. Check the notebook wording before any public use.
3. Hidden hypotheses in the sieve bound: no; the finite bound is unconditional.
4. Summability on the wrong set: not applicable (not landed).
5. Class version misstated: no.
6. Chen misattribution: the notebook frames it as literature only (per the report).
7. Old edits, paper edits, "new" wording: none.

## Verdict

T0, T1, T2, T4 and T5 are complete. T3 is about two thirds done, as predicted: the finite sieve bound is proved and unconditional, and only the denominator lower bound and the asymptotic packaging remain. One process issue: Apache-2.0 attribution and compliance for adapted external code.
