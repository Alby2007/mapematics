# Brief 92: independent scoring results

Scored 2026-12-24 by the reviewer, from a fresh clone (`/tmp/mp`) at `master` = `84083fd`.

## Verdict

**Full marks.**
- The source was verified from page images, and (2, 1, 1) is admissible.
- The multiplicity question was settled honestly: the reproduction does not say, so the proviso is carried into every record.
- The records were updated. The fidelity catalogue was regenerated against v48: 46 exact, 1 Lean stronger, 0 Lean weaker.
- A factual release-candidate record was written.
- No Lean changed, no paper edit was made after T0, and nothing was posted.

## Checks

| Check | Result |
|---|---|
| History linear from `31fbbf9`, no rewrites | yes |
| T0 (`bbafa16`): spec, Brief 91 scoring, paper md and docx v48; byte-identical; nothing else | yes (4 files) |
| Paper changed after T0 | no |
| Lean | no change. The baseline diff is empty. `FINGERPRINT_brief92.txt` is byte-identical to `FINGERPRINT_brief91.txt` (needed only by the records check). |
| `lake build` | OK, 18713 jobs |
| `bash PsiQ2/check.sh` | exit 0; 5663 entries unchanged; 0 broken links in 66 files; records check at brief 92; endpoint map 32, up to date; "gen_fidelity: 54 items, 122 mapped declarations, … up to date" |

## WS0, compared with my own reading of the 2020 paper (via fetch)

- **Hypotheses:** a, c ≥ 1, b ≠ 0, pairwise coprime, 2 ∣ abc, t large in terms of abc. This agrees with my reading. The builder read "≥" from the page image, which settles the symbol the text extraction lost.
- **Conclusion:** W(abc)/(31c)·B·t/(log t)², with s having at most two prime factors, each > t^{3/11}. My extraction had the "31c" garbled; the builder's page-image reading resolves it.
- **§3 application:** a = b = 1 and c = Q even. This agrees with my reading.
- **Multiplicity is not settled by the source.** This agrees with my check (the paper's semiprime definition and §3 do not decide it). The builder correctly derived that under the distinct-primes reading s = p₁²p₂ is allowed, so only Ω(s) ≤ 3 would follow. The proviso is the right outcome.
- **The converse is denied:** Lean states infinitude only.
- **The primary was not opened,** and the records say so.

## RELEASE_CANDIDATE.md, read

It is factual:
- the toolchain (Lean v4.36.0) and the mathlib revision;
- the fresh `#check`, `#print axioms` and `#print IsAlmostPrime` output;
- the gate table;
- the paper version, with the pending v49 points;
- the limitations: known via \[3, Theorem 25.11\] with the proviso; ineffective; infinitude only; the Sophie Germain conjecture open; the open obligations off the critical path;
- the reproduction steps, with measured times (about 18 min build, 326 s check, and an honest note of one transient cache-read failure).

It states that nothing has been posted.

## Housekeeping noted by the builder, not done by me

- `tmp/rc-clone` on the device. Its `lean/.lake/packages` is a link to the real mathlib packages. If it is removed, remove the link itself, not through it. Deletion is Alby's call.
- STATUS §4's paper map still describes v46. That is for a later records pass.

## Paper v49 (reviewer)

`paper/…md` is edited on the device, uncommitted, for the next brief's T0. It is exported to `Downloads/Sophie Germain primes and the arithmetic input 49.docx`, and p. 23 was render-checked.
- **§4, on the closest prime-valued result:** "stated in the literature as a consequence of the method … see [9]" becomes "the case (a, b, c) = (2, 1, 1) of Friedlander and Iwaniec's linear-form Chen theorem [3, Theorem 25.11], in the form reproduced in [17, Theorem 6]; see also [9] and the remarks after Theorem 41".
- **Theorem 38's remark:** "known: it is the case (2, 1, 1) of [3, Theorem 25.11], as reproduced in [17, Theorem 6]".
- **Theorem 41's closing paragraph:** it now states the general theorem (pairwise coprime, a, c ≥ 1, 2 ∣ abc), and the quantitative t/(log t)² form with the t^{3/11} condition, as reproduced in [17]. It states the specialisation, and that [3] was not consulted. It says [17] does not say whether multiplicity counts; we read it with multiplicity, as is standard, and the formal statement counts with multiplicity. Finally, it says the formal theorem states infinitude only, not the count or the size of the prime factors. The Halberstam sentence is removed, since it is superseded.
- **References:** [17] Garcia, Luca, Shi and Udell, J. Number Theory 208 (2020), 400–417.
- **Checks:** 0 nested sub/sup and 0 em dashes.

## Against predictions

All as predicted. (2, 1, 1) was admissible, the primary was not opened, and there was no stop. Multiplicity came out exactly as I expected: unsettled by the source, with the proviso carried.
