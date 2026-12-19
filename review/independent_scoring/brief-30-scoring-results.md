# Brief 30: independent scoring results

Scored 2026-12-19 against `holdout/brief-30-expectations.md`.
Tag `brief-30` = `5ecce0c4bc14444dde688d31cf29b86837d6dd7f` (= master). `brief-29` = `12a0861`, unmoved.

## What I checked myself

- Fresh fetch and checkout. History is linear from brief-29.
- Lean diff: 8 files, +77024, −3. The only deletions are in the docstring of `SophieGermain/SelbergOptimal.lean` (the repository name in the attribution), plus the added SPDX line and modification note. No code was changed, and all nine fingerprint baselines pass.
- Independent rebuild: `lake build PsiQ2 PsiQ2.Blueprint` succeeded (8288 jobs). `check.sh` passes.
- Forbidden-token grep outside Blueprint: nothing.
- `#check` and `#print axioms` by me for `truncatedSelbergDenominator_ge_log_sq`, `piSG_le_8000_of_two_pow99_le`, `piSG_le_20000_of_two_le`, `piSG_isLittleO_primeCounting` and `summable_inv_sophieGermain`: standard three only. `IsSophieGermain p = p.Prime ∧ (2p + 1).Prime`.

## Endpoints as built

- `truncatedSelbergDenominator_ge_log_sq`: R ≤ z, 256 ≤ R ⟹ (log R)²/64 ≤ D. So K = 64 and R₀ = 256. No Mertens estimate is used.
- `piSG_le_8000_of_two_pow99_le`: x ≥ 2⁹⁹ ⟹ π_SG(x) ≤ 8000x/(log x)².
- `piSG_le_20000_of_two_le`: **for all x ≥ 2**, π_SG(x) ≤ 20000x/(log x)². This is a uniform explicit bound, stronger than the brief asked.
- `piSG_isBigO`, `piSG_isLittleO_primeCounting` (density zero among the primes).
- `summable_inv_sophieGermain`: Summable (1/p) over the Sophie Germain subtype.

## Licence (T0)

Option (a) was taken. The repository now has `LICENSES/Apache-2.0.txt`, `THIRD_PARTY_NOTICES.md` (upstream URL `github.com/CGandGameEngineLearner/goldbach-proofs`, commit `c5e490de…`, path, licence, "no NOTICE present"), an SPDX line and modification note in the file, and a README exception line. I fetched the upstream page: it says the repository is licensed under Apache-2.0, and no NOTICE file was visible in the root listing. That matches the report.

**Residual point (minor):** the upstream path is `lean/Migrated/subfish-zhou/goldbach-lean/…`. The file appears to have been migrated from another author's repository (subfish-zhou/goldbach-lean), and the upstream page does not say where the migrated material came from. Apache §4(c) asks for any copyright and attribution notices in the source file to be kept. In the next brief, check whether the upstream file carried a copyright or author line and, if so, copy it into the file header and the notices; name the original author in `THIRD_PARTY_NOTICES.md` regardless.

## Scores

| Item | Prediction | Result |
|---|---|---|
| T0 licence | done; rewrite likely | Done by compliance (upstream Apache-2.0 confirmed); minor attribution follow-up above |
| T1 D ≥ log²R/K | done | Done (K = 64, R₀ = 256) |
| T2 piSG_le + BigO | done | Done (C = 8000 from 2⁹⁹; also C = 20000 for all x ≥ 2) |
| T2 littleO vs π | done, medium | Done |
| T3 summability | done | Done |
| T4 docs | done | Done (notebook, mathlib_readiness.md; no PR) |

## Failure modes

1. Licence fixed by deleting attribution: no; attribution was kept and expanded.
2. Rewrite changing types: not applicable; the fingerprint passes.
3. Hidden Mertens hypothesis: no.
4. Finite-range or x-dependent constants: no.
5. Wrong index set: no.
6. Old edits, paper edits, "progress toward the conjecture" wording: none.

## Verdict

All tasks are complete. The Sophie Germain track now has a complete, unconditional formal proof of π_SG(x) = O(x/(log x)²), with explicit constants, density zero among the primes, and convergence of Σ 1/p. One small attribution follow-up remains for the adapted file.
