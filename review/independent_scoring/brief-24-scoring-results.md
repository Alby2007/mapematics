# Brief 24: independent scoring results

Scored 2026-12-19 against `holdout/brief-24-expectations.md`.
Tag `brief-24` = `2675ac41a6a926903fa93fe2b6b7eeda28b41ba8` (= master). `brief-23` = `299df66`, unmoved.

## What I checked myself

- Fresh fetch and checkout. History is linear from brief-23; 8 commits.
- The Lean diff brief-23..brief-24 is **additions only** (12 files, +10347, 0 deletions), so no existing declaration was touched.
- Independent rebuild: `lake build PsiQ2 PsiQ2.Blueprint` succeeded (4756 jobs). `check.sh` passes.
- Forbidden-token grep outside Blueprint: nothing.
- `#check` and `#print axioms` run by me. Every endpoint uses only propext, Classical.choice, Quot.sound.
- Paper at the tag is identical to the reviewer's version (committed in T0, not edited afterwards).
- Survey CSV read directly: 60 primes, all four v3 checks True on every row.

## Endpoints as built

- `psiRatio_le_of_card_sylow_eq_two_mul_add_one`: odd order, every prime divisor ℓ satisfies q ≤ ℓ ≤ r, r ∣ |G|, normalizer ≤ centralizer, n_r = 2r + 1 ⟹ ψ′ ≤ 1/(r² − r + 1) + (q + 1)²/q⁴. This is the statement in the brief, with no extra hypotheses. Burnside comes from mathlib (`MonoidHom.ker_transferSylow_isComplement'`).
- `step1_prime_trichotomy`: index < 4r ⟹ index = r, or a cyclic normal Sylow r, or a cyclic Sylow r with n_r = 2r + 1 and normalizer ≤ centralizer.
- `q7_sharp`, `q13_sharp`: exactly the brief's form, with the constants tied to `qConfigValue 7 29` and `qConfigValue 13 53`. `q7_attained` and `q13_attained` are present.
- `q17_bound`: ψ′ ≤ 25945/1096641, with no extra hypotheses.

`Q2EqualityHypothesesV3` adds `u_upper_at_q`, `u_upper_eq_at_q` and `step4b_offq_strict`. All are purely numerical, and all are discharged for q = 7 and 13. It is a sensible split, since the off-q step4b cases are strict at both constants.

## Scores

| Item | Prediction | Result |
|---|---|---|
| T0 housekeeping | done | Done |
| T1 non-normal lemma | done (~75%) | Done, as stated |
| T2 Step 1′ + v3 | done | Done |
| T3 q = 7 | done | Done, with attainment |
| T4 q = 13 | done | Done; ℓ = 17, 19, 23 handled explicitly |
| T5 survey | matches the reviewer's table | **Matches exactly**: shape A for q ∈ {5, 7, 11, 13, 23, 29, 41, 53, 83, 89, 113, 131, 173, 179, 191, 233, 239, 251, 281, 293}; switch pairs (17, 19 → 23, 47), (31, 37 → 41, 83), (43, 47 → 53, 107), … |
| T6 q = 17 bound | ~70% | Done |
| T6 q = 17 equality | ~35% | Not done (allowed by the brief) |
| T7 audit | done | Done; audit added permanently to `AxiomAudit.lean` |

## Failure modes

1. n_r = 2r + 1 dodged by a hypothesis: no.
2. Burnside axiomatised: no, mathlib's theorem is used.
3. Extra hypotheses or detached constants on q7/q13: no.
4. "t not prime" skipped: the hypothesis ℓ ≤ r for every prime divisor is in the statement, which is what rules out t prime. Correct.
5. k = 3r not excluded: `step1_prime_trichotomy` assumes 5 ≤ q. Correct.
6. Crude bound at q = 13, ℓ = 17, 19: no, handled with explicit composites.
7. Edits to old statements: none (additions only).
8. Survey tail: documented (E(ℓ) < 1/ℓ, scan until ℓ·W ≥ 1).
9. Paper edited or "new" wording: no.

## Verdict

Core complete, stretch partly done. The sharp bound with full equality classification is now formally verified for q = 3, 7, 13 and every Sophie Germain prime. The q = 17 bound is verified; its equality case needs the second extremal shape, which is Brief 25's T0b.
