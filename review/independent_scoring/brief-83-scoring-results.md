# Brief 83: independent scoring results

Scored 2026-12-24 by the reviewer, from a fresh clone (`/tmp/mp`) at `master` = `ac0ee8e`.

## Verdict

**Full marks.**
- The records are consistent at Brief 82/83.
- Two new checks run in `check.sh` and pass on a fresh clone: `tools/check_records.py` and `tools/gen_endpoints.py --check`.
- The open obligations are classified with evidence.
- One obligation is proved under WS2's narrow rule.
- The source notes are consolidated.
- The Siegel–Walfisz survey is written against the pinned mathlib and GSM 203 at the page.

No mathematical claim changed.

## Checks

| Check | Result |
|---|---|
| History linear from `9f66fb9`, no rewrites | yes |
| T0 (`0b656d1`): spec, Brief 82 scoring, paper v46; byte-identical; nothing else | yes (4 files) |
| `lake build` | OK, 18673 jobs |
| `bash PsiQ2/check.sh` | exit 0; "records check: latest brief 83, 34 registry entries, 0 disagreement(s)"; "endpoint map: 30 endpoints, up to date"; 5036 fingerprint entries (all 5032 unchanged); 0 broken links in 63 files |
| Frozen or registered statements touched | none; `CharacterObligations.lean` and `AnalyticObligations.lean` unchanged |
| Existing baseline lines changed | exactly one: `gaussSumNormPrimitive_obligation` from open to proved |

## WS2: the proof

`gaussSumNormPrimitive_proved : gaussSumNormPrimitive_obligation`, in the new file `GaussSumNorm.lean`. The registered statement is ∀ q [NeZero q] χ primitive, ‖gaussSum χ stdAddChar‖ = √q. It is discharged from mathlib's `DirichletCharacter.norm_gaussSum_stdAddChar` (`LSeries/Nonvanishing.lean` import), with standard axioms only. That falls within the brief's rule of under 150 lines with no new hypothesis.

## WS2: the classification (STATUS §3.1)

- **(a)** `siegelWalfisz_obligation`, a premise of 30 headlines.
- **(b) superseded:** `chenL3MissingSpan`; `largeSieve_obligation`; `bilinearDistribution_obligation`; `RestrictionAwareSmallConductorInput`.
- **(c) misregistered:** `typeIICharacterSum_obligation`.
- **(d) other track or open in mathematics:** `Thm9Statement`; `SGDyadic`.

Two classifications differ from the reviewer's guesses, both with evidence:
- `largeSieve_obligation` is (b), not (d): it is the classical N + Q², superseded by the proved πN + Q² form.
- An old STATUS label ("sharp constant") was wrong and is corrected.

Both are accepted.

## WS3: the endpoint map

`docs/ENDPOINTS.md` lists 30 endpoints, 21 current and 9 superseded. The current Chen row is `exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz` | Theorem 40 | `siegelWalfisz_obligation` | current. The Theorem 38 and 39 endpoints keep their premises, marked superseded. Regeneration is checked in `check.sh`.

## WS4: the source notes

The consolidated section S1–S6 is appended to `docs/corrections.md`, append-only, with nothing deleted.

## WS5: the survey (`docs/siegel_walfisz_survey.md`, 180 lines)

- **Pinned mathlib commit** `fc4f59e5…`. The mathlib names were checked by `#check`. The reviewer spot-checked three: `Analysis/Complex/BorelCaratheodory.lean`, `JensenFormula.lean` and `PhragmenLindelof.lean` all exist.
- **The target and its fidelity:** GSM 203 Theorem 12.1 (p. 118) has an absolute c. The registration lets c depend on A, so the print implies it; this is consistent with the reviewer's audit.
- **The route** (GSM 203 chs. 11–12, read at the page): the zero-free region with at most one exceptional zero (Theorem 12.3), the explicit formula (Theorem 11.3) and Theorem 12.4, Siegel's theorem (12.9–12.10, ineffective), then Theorem 12.1.
- **Missing from mathlib:** any error term; uniformity in q; a zero-free region; the exceptional zero; Siegel's theorem; Perron's formula for Dirichlet series; the explicit formula.
- **Present in mathlib:** L(s, χ) continued with its functional equation; non-vanishing on Re s ≥ 1; Borel–Carathéodory; Jensen; Phragmén–Lindelöf; Cauchy's theorem on rectangles.
- **PrimeNumberTheoremAnd:** Apache 2.0, archived; a ζ zero-free region and Perron/residue files; nothing found for L(s, χ) uniformly in q.
- **Proposed sequence:** SW1–SW6, about 10,000–16,000 lines. The hardest step is the uniform bounds for L, L′/L and the Γ factor (SW2), then Siegel's theorem (SW5).

## Against predictions

| Item | Predicted | Result |
|---|---|---|
| WS1 records plus checks | ~85% | done |
| WS2 classification | ~90% | done |
| WS2 gaussSum proved | ~50% | done |
| WS3 endpoint map | ~80% | done |
| WS4 | ~90% | done |
| WS5 survey | ~80% | done |

None of the failure modes occurred.

**Commit order.** The commits are out of workstream order (WS2 proof → WS3 → WS1 → WS4 → WS5 → WS2 classification → records and freeze). The reason is that the new records check would fail on intermediate states. That is acceptable and disclosed.

## Notes

1. **Paper.** No change is needed for this brief. v46 is committed; its declaration list does not include `gaussSumNormPrimitive_proved`, which concerns a mathlib-supplied identity the paper already describes as taken from mathlib.
2. **Next.** The Siegel–Walfisz programme. At 10,000–16,000 lines over six stages, it is about twice the linear-sieve programme. The survey's SW1–SW6 is the starting plan; the first brief should begin with the lowest-risk foundation and a fidelity extraction of GSM 203 ch. 11–12 statements.
