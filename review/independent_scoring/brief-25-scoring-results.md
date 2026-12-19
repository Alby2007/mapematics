# Brief 25: independent scoring results

Scored 2026-12-19 against `holdout/brief-25-expectations.md`.
Tag `brief-25` = `b85daf776f086b509d9a78f298c820bcb9066e53` (= master). `brief-24` = `2675ac4`, unmoved.

## What I checked myself

- Fresh fetch and checkout. History is linear from brief-24.
- Lean diff: 17 files, +14445, −9. The only deletions are the 9-line placeholder docstring in `GeneralQ/Equality.lean`, which since Brief 22 had said that no equality statement existed yet. No proved declaration changed, and `check.sh` confirms all four fingerprint baselines.
- Independent rebuild: `lake build PsiQ2 PsiQ2.Blueprint` succeeded (5998 jobs). `check.sh` passes.
- Forbidden-token grep outside Blueprint: the only `decide` uses are four old small `psiC` evaluations and one `ZMod 7` fact from earlier briefs. Nothing new; no native_decide or set_option.
- `#print axioms` run by me on `generalQ_sharp_of_sgCondition`, `generalQ_sharp_le`, `q17_sharp`, `configMax_attained` and `generalQ_sharp_q7`: standard three only.
- Paper at the tag is the reviewer's version (committed in T0).

## Definitions inspected (the non-vacuity checks)

- `IsConfigMax q c` = `IsGeneralQConfigurationMaximum q c` = (c is a configuration value) ∧ (every configuration value ≤ c). It has an attainment clause, so it is not vacuous.
- `IsQConfigurationValue q v` = ∃ p prime, q ∣ p − 1, v = qConfigValue q p.
- `IsSGConfigurationValue q v` = ∃ ℓ p prime, **q < ℓ**, ℓ ∣ p − 1, v = sgConfigValue ℓ p. This is the Brief 23 fix.
- `sgConfigValue ℓ p = (1 − u p 1)/psiC ℓ + u p 1`, with psiC ℓ = ℓ² − ℓ + 1. Correct.
- `IsPrimePrimeExtremalAt ℓ p G` = ∃ m > 0, coprime to ℓp, G ≃ E.group × C_m. `q17_attained` gives a kernel of order 1, so the action is faithful.
- `SGCondition` is exactly as specified.
- `GeneralQConjecture q` (Brief 22) = ∃ M, IsGeneralQConfigurationMaximum q M ∧ every scoped G has ψ′ ≤ M. `generalQConjecture_of_sgCondition` bridges to it without editing it.

## Scores

| Item | Prediction | Result |
|---|---|---|
| T0b second shape + q17 equality | (carried over) | Done: `q17_sharp` with `↔ IsPrimePrimeExtremalAt 23 47 G` |
| T1 configuration maximum | done, medium | Done (`exists_configMax`, `configMax_attained`) |
| T2 maximality → v3 | done | Done |
| T3 SGCondition → step1 | done | Done, uniform |
| T4 unified equality | medium | Done; ties handled without choosing a maximiser |
| T5 conditional theorem | ~70% | **Done**, with no extra hypotheses |
| T6 Lean N = 1000 | likely | Done (997 norm_num certificates; generator committed). N = 10000 not attempted (~40% predicted) |
| T6 Python bound | ≥ 10⁷, 0 failures | 10⁶, 0 failures; max ratio 83/59, matching the reviewer's C check to 5·10⁷ |
| T7 q = 5, 7 unified | ~40% | Done |
| T8 audit | done | Done |

## Failure modes

1. SGCondition smuggled or extra hypotheses: no. The endpoint takes only q prime, q ≥ 11, SGCondition q and IsConfigMax q c.
2. IsConfigMax vacuous: no (attainment clause; existence and attainment proved).
3. Unique maximiser assumed: no.
4. Step 1 by case split: no.
5. decide/native_decide on big numbers: no.
6. "Solved" wording: the docstring states that the interval statement is open.
7. Conjecture edited: no, bridged.
8. Paper edited: no.

## Verdict

Every task done except the N = 10000 stretch. Formally verified: for every prime q ≥ 11 satisfying SGCondition, the sharp bound c(q) and the classification of the extremal groups. It holds unconditionally for every odd prime q ≤ 1000 (q = 3, 5, 7 via the earlier theorems, q = 5 and 7 in unified form). By computer search (not Lean), SGCondition holds to 10⁶ (Devin) and 5·10⁷ (reviewer), which extends the result to those q mathematically.
