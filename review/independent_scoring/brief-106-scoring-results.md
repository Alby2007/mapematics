# Brief 106: independent scoring results

Scored 2026-12-25 by the reviewer, from a fresh clone (`/tmp/mp`) at `master` = `9986c0d`.

## Verdict

**Full marks, with one process note (disk).**
- **The survey is careful:** read-only; "OpenAI claims" language; Apache-2.0 recorded; 33 rows with exact transcriptions; negative results with search terms.
- **It answers the question.**
  - Group A has hits in all five topics, but every one is weaker than or different from what Job 2 needs. The Kloosterman bound has exponent 3/4, not Weil's 1/2. There is no Petersson or Kuznetsov formula, no Maass forms and no Deshouillers–Iwaniec bound.
  - **The Job 2 costing is unchanged** (about 35–80 briefs).
  - The one "implies ours" pair is an additive large sieve with constant M + Q². It implies the old open `largeSieve_obligation`, which no consumer needs, since every consumer uses the proved πN + Q² form.

## Checks

| Check | Result |
|---|---|
| History linear from `c86903b`, no merges, 6 commits | yes |
| T0 (`da341fa`): spec and Brief 105 scoring, byte-identical | yes (2 files) |
| Files changed since brief-105 | `docs/INDEX.md`, `docs/openai_math_survey.md`, the notes (§61), plus T0. **No `.lean` file.** |
| Anything from `tmp/openai-math/` tracked | no |
| "Proved" or "verified" applied to the BSD claim | none found |
| Freeze commit | message describes the freeze |

Since no Lean changed, I did not rebuild. The fingerprint and baseline are untouched.

## Spot-checks against the clone (mine, read-only, at `25d68c0`)

- **A1.6** `standardSum_bound` (`lean/OAI/NumberTheory/Jacobsthal/Estimates/ScalarErrorBudget.lean:233`): ‖S(h, k; N)‖ ≤ τ(N)²·N^{3/4}·(N, h, k)^{1/4}. Transcribed exactly.
- **B8.1** `PublishedAdditiveLargeSieve` (`lean/OAI/NumberTheory/Ostmann/Preliminaries/PublishedAdditiveSieve.lean:30`): Σ_{q≤Q} Σ_{(h,q)=1} |Σ_n c_n e(n h/q)|² ≤ (M + Q²)·Σ|c_n|². Transcribed exactly.
- **The licence file** is Apache License 2.0.
- **A minor point:** the survey's paths omit the clone's leading `lean/` directory. They are correct relative to the Lean root, but not to the repository root. No action needed beyond a note.

## Process note: disk

The device is at **4.0 GB free** (686 of 690 GB used), below the 5 GB rule. The release turned out to be 235,902 `.lean` files, about ten times the figure in my spec. The builder reported this and deleted nothing, which is the right handling. My spec should have warned that the clone might be large.

**Brief 107's Step 0 will stop at under 5 GB.** Before it runs, space must be freed. Two gitignored scratch clones are candidates, and deleting them is Alby's call:
- `tmp/openai-math/` (the survey is complete);
- `tmp/fresh-100/` (about 12 GB, the Brief 100 fresh-clone check).

## Against predictions

| Item | Predicted | Result |
|---|---|---|
| Clone at a recorded commit; toolchain and licence | ~85% | yes (after a blobless, sparse clone) |
| Newer mathlib or a fork | ~70% | a different pin (Lean 4.34.1; mathlib `d13f23b`, not an ancestor of ours) |
| A licence stated | ~75% | Apache-2.0 |
| Hasse's bound | ~55% | yes (a_p² ≤ 4p) |
| Kloosterman sums defined | ~25% | yes (with twisted multiplicativity) |
| The Weil bound | ~10% | no (3/4 only) |
| Hecke or newforms | ~60% | weight-2 newforms on Γ₁(N) and a Petersson pairing |
| The Petersson trace formula | ~15% | no |
| Kuznetsov, Maass or DI | ~5% | no |
| Group B PNT-in-progressions or zero-free region | ~40% | yes, several (SW in three forms, BV at ½, zero-density) |
| Group B sieve weights | ~10% | a dimension-2 fundamental lemma |
| Any "implies ours" | ~10% | one (the large sieve, of little value) |
| Job 2 costing changes | ~10% | no |
| No `.lean` change, nothing tracked | ~95% | yes |

## Recommendation on the one pair

**Option (c), nothing,** or at most (a), a citation in the notes. The old `largeSieve_obligation` is superseded by the proved uniform form, so porting adds a dependency for no consumer. Alby's call.

## Paper

No change.
