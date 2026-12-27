# Math Atlas: Brief 114

A research brief, computation only: can the 3/11 argument be made to need a lower-sieve level of 4/7 or less? If so, H₂ only has to reach BFI's fixed-class level, and Job 2's target shrinks to the residue-class question. If not, find out which term makes 0.578 essential, and by how much.

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

## Why this brief

Theorem 42 needs H₂ at 29/50; the argument's computed minimum is about 289/500 ≈ 0.578 (notes §59.1). BFI I Theorem 10 reaches 4/7 ≈ 0.5714 for a fixed class. Brief 113's interval computation (notes §68) found that **at level 4/7 the current weighting does not reach 3/11**, even with exact switched densities and only a positive margin:

| Densities | Budget | Largest α at θ = 4/7 |
|---|---|---|
| grid 1/400 | full | 27/101 ≈ 0.2673 |
| exact | full | 17/63 ≈ 0.2698 |
| grid 1/400 | positive | 10/37 ≈ 0.2703 |
| exact | positive | 31/114 ≈ 0.2719 |

So finer grids alone cannot close the gap to 3/11 ≈ 0.2727. Something structural must change: the weighting, the use of S₂, or the level of the switched sums. This brief measures each lever.

**Hard requirements:**
- **No Lean.** Python only (`mpmath` interval arithmetic or exact `Fraction` where possible), scripts under the gitignored `tmp/b114/`, results in the notes. No `.lean` file changes.
- **Rigour labels.** A reported margin at a point must be interval-rigorous. A search over parameters may be floating point, and must say so. Every number is "our analysis, not in Lean".
- **Opened sources only** for any literature claim, with pages. Quotations under 15 words.
- Nothing is called new. Nothing claims the 3/11 count is closer to unconditional than it is.

## Read first

- `AGENTS.md`; notes §59.1 (the level computation and its method), §68 (the 4/7 computation), §§55–57 and Brief 101's frontier notes (the weight families the library supports, and the level-½ frontier 0.158).
- The Lean definitions the margin is computed from: `chenMarginDiagL` (`ChenMarginLevel.lean`), `chenMarginGen` (`ChenMarginGeneral.lean`), the switched-grid files (`SwitchedGrid311.lean`), `sieveSmallF0`, `sieveF0`. The computation must model **exactly** what the library's assembly could consume, so a positive result can become a Lean brief without changing the argument.
- Brief 113's script for the 4/7 table, if it is under `tmp/`. Reuse it.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop and report; delete nothing. Verify `git status`. **Push the `brief-113` tag** (at `6997785`), and verify `master` and the tags `brief-65` to `brief-113` with `git ls-remote`. Create `brief-114` locally at the end and do not push it. Push `master` at the end.

## T0. Reviewer files (one commit, unchanged)

Commit these unchanged:
- `specs/math-atlas-brief-114.md`;
- `review/independent_scoring/brief-113-scoring-results.md`;
- the paper at v60 (md and docx, already modified in the working tree).

v60 restates Hypothesis (WF_θ) as H₂ and points Theorem 42 at `chenCount311_lower_of_wf`. Run `check.sh` after T0; the fidelity check should agree with v60. Report if it does not, and regenerate the catalogue if it is only out of date.

## WS1. Reproduce the baseline (notes §69.1)

One script, `tmp/b114/margin.py`, that computes the margin at given (α, θ, switched level, densities, budget) and reproduces, to the stated precision:
- the Brief 110 margin at α = 3/11, θ = 579/1000 on the formal grid (doubled margin about 0.016545 against the 0.01 budget, D₁ ≈ 0.0848329);
- the minimum level about 289/500 at grid 1/400, and 577/1000 at 1/800 (notes §59.1);
- the four rows of the 4/7 table above.

If any value does not reproduce, **stop and report** before going on. Every later lever is measured with this script.

## WS2. Where the deficit is (notes §69.2)

At α = 3/11 and θ = 4/7, with exact densities and the full budget, write the margin as main term minus each subtracted term (the switched upper bound for each column, the diagonal piece, and whatever else `chenMarginDiagL` subtracts). For each term, give:
- its value;
- its derivative with respect to θ and to the switched level;
- the reduction in that term alone that would make the margin reach the full budget.

The output is the size of the shortfall in the units the levers act on.

## WS3. The levers (notes §69.3), each measured with WS1's script

For each lever, report the **minimum lower-sieve level for α = 3/11** (full budget and positive margin) and the **largest α at θ = 4/7**, with the switched sums kept at level ½ unless the lever says otherwise.

1. **The S₂ term with β > α.** The current assembly takes β = α, so S₂ is empty and the upper sieve is unused. Chen's weighting allows y > z with an upper-sieve S₂ term on {2p + 1}. Search β over (α, ½). The upper sieve's level is a separate parameter: report it at level ½ (available unconditionally through the proved Bombieri–Vinogradov route) and, separately labelled, at higher levels.
2. **Other weightings the library's general assembly can express.** `chenMarginGen` and the diagonal/level assemblies take (α, β) and grid families. Search the families Brief 101 mapped, and any others the existing Lean assembly accepts without new lemmas. Say which family gives the best level.
3. **A higher switched level.** Treat the switched-sum level φ as a parameter above ½. Report the curve: for each φ in a grid from 0.50 to 0.60, the minimum lower-sieve level for 3/11. Label it plainly: **a switched level above ½ is a further unproved hypothesis**, a Bombieri–Vinogradov-type statement for primes beyond ½, itself of BFI type. This lever only shows the trade-off; it does not lower what must be assumed overall unless the curve crosses 4/7 cheaply.
4. **Weightings from the literature.** Search the opened literature for the weighting used to reach exponent 3/11 for Chen-type problems. Candidates: the Green–Tao reference to Iwaniec's notes (already found unavailable, notes §55); later papers on Chen primes with large prime factors; Halberstam–Richert's treatment of Chen's theorem. Cite only what you open, with pages. If a weighting is found, model it with WS1's script only if the library's assembly could express it. Otherwise describe what new Lean it would need, in one paragraph.

For each lever give one line: the level for 3/11, the α at 4/7, rigorous or floating point, and whether the library could consume it without new lemmas.

## WS4. Conclusion (notes §69, a paragraph at the top)

One of:
- "**Lever L reaches 3/11 at level ≤ 4/7 with switched sums at ½**, margin m at the reported point, rigorous; the library can consume it with [these] changes." Then propose, in the notes only, the outline of a Lean brief that would restate Theorem 42 at H₂(4/7 + δ). Do not write Lean.
- "**No lever reaches 4/7 with switched sums at ½.**" Then give the best level reached, the lever, and the shortfall from WS2. Give the cheapest combination of levers (including a higher switched level) that would reach 4/7, and what it would assume.

## WS5. Records and freeze

- Notes §69, with the conclusion at the top.
- `STATUS` and `README`: one sentence on the result, with the conditional status unchanged.
- No change to the baseline, fingerprints or Lean. `CHECK_EXIT:0`.
- Commit every records edit before the freeze. The local tag `brief-114`, not pushed. Push `master` and confirm with `ls-remote`.
- **Do not edit the paper.**

## Stop rules

- If WS1 does not reproduce the baseline, stop and report.
- **Never claim** that a lever proves anything, that H₂ is weakened in Lean, or that the 3/11 count is unconditional. Never attribute a weighting to a source you did not open.
- No Lean changes of any kind.

## Constraints

- Never rebase, amend, squash or force-push. Never move a pushed tag. Keep LF line endings. Write nothing outside the repository except scratch files under the gitignored `tmp/`. Never read `.env`. Never commit any copy of a paper.
- No posting, no emails to authors. Do not bump mathlib.

## Report

- T0 and the fidelity check against v60.
- WS1: the reproduction table.
- WS2: the term-by-term deficit at (3/11, 4/7).
- WS3: one line per lever.
- WS4: the conclusion.
- Sources opened and not opened; freeze results; commit hashes; and the local tag.
