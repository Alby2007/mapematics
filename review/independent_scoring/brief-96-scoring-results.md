# Brief 96: independent scoring results

Scored 2026-12-25 by the reviewer, from a fresh clone (`/tmp/mp`) at `master` = `e4a9862`.

## Verdict

**Full marks.** It is an analysis brief done properly:
- the sources are tabulated, including the ones it could not open;
- it corrects my reference 18;
- it gives a rigorous (interval) answer to "what level would Chen's weights need for 3/11";
- it finds a clear 2p + 1 obstruction (the residue class);
- it ends with a ranked cost map.

Nothing in Lean changed. Its own reasoning is labelled as such. No claim of 3/11 or 1/8.

## Checks

| Check | Result |
|---|---|
| History linear from `e9f020a`, no merges, 8 commits | yes |
| T0 (`ad53f5d`): spec, Brief 95 scoring, paper v52 md and docx; byte-identical (`cmp`); nothing else | yes (4 files) |
| Paper changed after T0 | no |
| Lean files changed | none; `FINGERPRINT_brief96.txt` is identical to `FINGERPRINT_brief95.txt` (`cmp`) |
| Obligation baseline | unchanged (empty diff) |
| `lake build` | OK, 18731 jobs |
| `bash PsiQ2/check.sh` | exit 0; 0 broken links in 66 files; records check at brief 96; 38 endpoints; gen_fidelity up to date |
| **`run_levels.py`, re-run by me** (exit 0) | reproduces every reported number exactly (below) |
| Freeze commit | freeze files only; message describes them |

## The interval results, as re-run

- **Regression:** at α = 1/10 with all levels 0.499, M ≥ 0.0176854, which is Brief 94's value.
- **α = 1/8 at level 0.499:**
  - M ≥ 0.0037653 with β = 1/3;
  - M ≥ 0.0121143 with β = 7/24 + 10⁻⁴.
- **α = 3/11:**
  - all three levels at 0.571: M ≥ 0.0062125;
  - sieve levels at 0.571 and switched sums at 0.499: M ≥ 0.00096257;
  - all levels ≤ 0.565, over every β: M ≤ −0.0028341;
  - lower sieve at ≤ 1/2, other levels ≤ 0.6, over every β: M ≤ −0.0334576.

**The bounds over all levels** rely on monotonicity in each level, which the docstring of `Mup_allbeta` states: S₁ rises with the lower-sieve level, S₂ falls with the upper level, and the switched term falls with t₃. That is standard for f and F, but it is argued rather than enclosed. I accept it, with this note.

## WS0, checked

The journal page (DOI 10.5802/jtnb.538) gives Green and Tao, J. Théor. Nombres Bordeaux 18 (2006), no. 1, pp. 147–182. **My 187 was wrong.** The builder's correction is right and is applied in v53.

## WS1 and WS3, assessed

- **The table is consistent with what I saw:** the seminar note and Bordignon et al. both use z = N^{1/8}, y = N^{1/3}.
- **The source behind 3/11.** Tao's comment pointing to Opera de Cribro §25.6 is the one located lead. My own search found a second, independent pointer: Li (arXiv 2309.03218) refers to Ross's PhD thesis and [14, Sect. 25.6] for results of this kind. A further lead: Ross's thesis.
- **The residue-class point** is correct and decisive. Bombieri–Vinogradov takes the maximum over classes, so level 1/2 is class-blind. The BFI-type theorem at 4/7 (as stated in Lichtman, Thm 2.2) needs a fixed integer class, and for 2p + 1 the class is −2̄ mod d. Its labels ("our analysis") are right.

## Against predictions

| Item | Predicted | Result |
|---|---|---|
| Ref 18 correct as written | ~80% | no (end page 182) |
| Seminar note at 1/8, 1/3 | ~90% | yes |
| An opened source states the mechanism | ~20% | no |
| Regression | ~90% | yes |
| 1/8 positive at level 1/2 | ~80% | yes |
| Only the lower level raised to 4/7 reaches 3/11 | ~30% | no; both sieve levels are needed |
| Some combination reaches 3/11 | ~45% | yes, near 0.567–0.571 |
| 2p + 1 transfers by a change of variable | ~55%; "unclear" ~35% | "unclear" (the theorem as stated does not cover it) |
| Route 1/8 ranked first | ~60% | yes |

## What this settles, and what it does not

- **The exponent question now has a clear map:**
  - 1/8 needs no new analytic input, only a new margin proof plus re-running the pipeline (two to four briefs);
  - 3/11 needs both sieve levels near 4/7 for {2p + 1} (a well-factorable linear sieve and a BFI-type theorem in the class −2̄ mod d), with little margin left.
- **The literature claim for (2, 1, 1)** therefore rests on something the project cannot yet see: either FI §25.6 has a mechanism not tested here, or the residue-class issue is handled there. **Reading §25.6 is the cheapest next step,** and it needs the book, not Lean.

## Paper v53 (reviewer)

Made from v52 in a scratch copy; regenerated; p. 23 render-checked; 0 nested sub/sup; 0 em dashes.
- **Theorem 41's remark** gains two sentences, labelled "by interval computation, not in Lean":
  - sifting to x^{3/11} with these weights needs sieve remainders for {2p + 1} at a level near x^{4/7}, beyond the x^{1/2} available;
  - the theorem located at that level is for a fixed integer class, while d | 2p + 1 puts p in the class of −1/2 mod d;
  - at level x^{1/2} the computation reaches x^{1/8}.
- **Reference 18:** pp. 147–182.
- Committed to the device repository (uncommitted in git, for the next T0), and copied to `Downloads/… 53.docx`.
