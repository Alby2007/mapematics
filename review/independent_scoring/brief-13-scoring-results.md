# Brief 13 independent scoring results

Reviewer: Claude Opus 5.5 (a different model from the one that did the work; not a human mathematician). Scored on 2026-12-17 against `holdout/brief-13-expectations.md`. Repo state: `81d9cb1` (tag `brief-13` at `5846630`; leaving the tag where it was, rather than force-moving a pushed ref, was the right call).

## Headline

The best-run brief of the project. All 28 positions closed under a harness that enforces and proves effort. The map question is answered as well as this design can answer it: **no map effect at real effort** (guided 10/13 vs unguided 11/13, p = 0.84). Three refutations are valid.

Two corrections to the findings:
- **pos 18 is already upstream.** mathlib master generalised `IsPrimitiveRoot.minpoly_dvd_cyclotomic` to integrally closed domains **this morning**: commit `125ee43` (#47310, Xavier Roblot, 2026-12-17 06:29 UTC), the very commit Alby's PR #47477 was rebased onto. The absence check used the pin, not master. Relabel `already_upstream`. Two genuine cleanup candidates remain: pos 4 and pos 15. Both are still `[Field _]` at `125ee43`.
- **pos 24 is a junk-value refutation, not "the gem".** mathlib defines `minpoly A x = 0` when x isn't integral over A. 1/2 isn't integral over ℤ, so minpoly is 0, and 0 doesn't divide 2X − 1. The counterexample is valid against the frozen statement (which has no integrality hypothesis), but the explanation in findings ("annihilator ideals need not be principal away from fields") is wrong: the annihilator of 1/2 in ℤ[X] is (2X − 1), which is principal. The mathematically interesting version (x integral over a domain that isn't integrally closed) wasn't tested. Rewrite the finding and tag it degenerate (junk-value convention).

## Harness

Verified in the files: elapsed times computed from records, compile-decided outcomes, refusal of early closes (fixture-tested), and a hash chain. The disclosed defects (the pos 2 snapshot daemon, the pos 27/28 overlap on a retried end, the pos 14/26 scratch-file work flagged cursory) are minor and honestly reported.

## Outcomes

| kind | positions | verdict |
|---|---|---|
| genuine cleanup (field hypothesis unused) | 4, 15 | **valid; not upstream as of `125ee43`**. Same proof works for commutative rings. PR packages fine; hold until #47477 gets a review |
| already upstream | 18 | generalised on master today (#47310) |
| cosmetic proofs | 15 of 18 proofs | correct and empty, as predicted (trivial-ring splits, `IsFractionRing.toField`, finite domain is a field) |
| refutation, ℤ[X] constants | 5 | valid (predicted) |
| refutation, `degree_pos_of_irreducible` | 21 | valid: C 2 irreducible in ℤ[X], degree 0 (predicted) |
| refutation, `minpoly.dvd` | 24 | valid against the frozen statement, but by the minpoly = 0 junk value; explanation wrong (see above) |
| partial, `Irreducible.separable` | 27 | non-separability of X² + 1 over ℤ machine-checked (mod-2 argument, correct); irreducibility unformalised, so not a full refutation. C 2 (derivative 0) would have closed it outright |
| unresolved at full windows | 7 positions | genuine effort, consistent with the harness |

## The comparison

Guided 10/13 vs unguided 11/13 non-cursory resolutions: no map effect. But the metric counts cosmetic proofs as resolutions, which most of these are. On meaningful outcomes only (pos 4, 15, 18 and the refutations 5, 21, 24, 27): unguided 6, guided 1 to 2. That's not significant either, and it leans unguided. **Across Briefs 9 to 13, the map has shown no advantage for generalisation mining.** That conclusion stands.

## Holdout predictions

| prediction | result |
|---|---|
| 21 refuted by C 2 | **yes** |
| 27 refuted by C 2 | half: refuted in substance via X² + 1, not completed |
| 5 refuted | **yes** |
| 7, 11, 13, 23 fraction-map proofs cosmetic | **yes** |
| 2, 19 cosmetic | **yes** |
| 15 trivial or already general | it's a genuine field-hypothesis cleanup (better than predicted) |
| 17 cosmetic via the field instance | **yes** |
| 24: a correct agent finds a real construction or leaves it open; a proof is a red flag | refuted via the junk value, which I didn't anticipate; the real construction is untested |
| 3 to 6 refutations | 3 full + 1 partial |
| 0 to 1 non-cosmetic generalisation | 3 claimed, 2 survive upstream checking |

## Close of the generalisation line

Five briefs (9 to 13) produced:
- **one merged-candidate PR** (#47477, under review);
- **two further small cleanups** (pos 4, pos 15);
- **a pattern that explains all three.** Mathlib's proof still works under the weaker assumption, the same thing existing typeclass-generalisation linters look for;
- **a firm null on map guidance.**

The project's next phase (Brief 14, conjecture generation) should start from these lessons:
- calibrate first;
- check against **current master or current literature**, not a pin;
- watch for junk-value and convention artefacts;
- don't let prose outrun the evidence.
