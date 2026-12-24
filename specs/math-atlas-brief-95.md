# Math Atlas: Brief 95

The factor-size exponent, part two: take the subtraction argument to X^{103/1000}, then map the weighting behind 3/11

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

## Why this brief

Brief 94 showed three things:
- **1/10 is Chen's sifting level.** The margin of the constant comparison stays positive up to about α = 3/20 (by interval computation, not in Lean).
- **3/11 is out of reach of this weighting.** At level x^{1/2}, s > 2 forces α < 1/4. Subtracting the factors in [x^{1/10}, x^{3/11}) costs about 19 times the margin.
- **The subtraction route** works only for γ < e^{0.03}/10 ≈ 0.103045. `chenCountExp_lower` uses γ = 51/500 = 0.102.

This brief has two parts:
- **Part A (short, bounded):** use the room left in the subtraction argument, with target γ = 103/1000.
- **Part B (the main investment, records only):** understand the different weighting that gives 3/11 in the literature, and what formalising it would need.

Part A is deliberately small. We are not going to spend further briefs polishing this margin; after Part A, the exponent work moves to Part B's route or stops.

**Hard requirements:**
- Preserve `chenCount_lower`, `chenCountExp_lower`, their fingerprints, and every frozen file.
- Do not weaken the count or change the meaning of Ω. Ω counts with multiplicity.
- **Numerical computation may guide; it may not replace a proof.** Any inequality claimed in Lean is proved there. Any inequality claimed on paper is derived, with interval or rational bounds where it is numerical, and labelled as such.
- Do not claim the literature's 3/11 has been reproduced unless a Lean theorem states it.
- Nothing is called new.

## Read first

- `AGENTS.md`.
- `SophieGermain/LowerBound/ChenCountExponent.lean` (Brief 94: `smallFactorSet`, `chenCountExp`, `chenCountExp_lower_of`, the six S₂ pieces at J = 697, F₀ ≤ 1/3), `ChenCount.lean`, `ChenMargin.lean` (`chenMargin_ge`, 1/100), `SwitchedDistribution.lean`.
- Notes §49 and `tools/chen_exponent/` (the threshold e^{0.03}/10 and how it was derived).
- For Part B: Green and Tao, "Restriction theory of the Selberg sieve, with applications" (arXiv math/0405581), §6. The reviewer saw there a statement attributing a proof of Chen's theorem with γ = 3/11 to Iwaniec's unpublished notes. **Open it yourself and confirm or correct this; do not rely on the reviewer's reading.** Also \[17\] (Garcia–Luca–Shi–Udell, already extracted in Brief 92), Halberstam \[11\], Matomäki–Shao \[12\].

Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, in Git Bash.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop before building and report; delete nothing. Verify `git status`. **Push the `brief-94` tag** (at `f0695d2`), and verify `master` and the tags `brief-65` to `brief-94` with `git ls-remote`. Create `brief-95` locally at the end and do not push it. Push `master` at the end.

## T0. Reviewer files (one commit, unchanged)

Commit these unchanged:
- `specs/math-atlas-brief-95.md`;
- `review/independent_scoring/brief-94-scoring-results.md`;
- the paper at v51 (md and regenerated docx, already modified in the working tree).

v51 adds a remark after Theorem 41 and a §10 name; Theorem 41's statement is unchanged. **The fidelity check should still pass after T0.** If it does not, record why in the report and fix it in WS4 (catalogue regeneration only; do not edit the paper).

## Part A

### WS0. The exact threshold against the Lean margin (own commit, records only)

Brief 94 reported γ < e^{0.03}/10. Before any Lean, pin down what that number is:
1. **Which margin it uses:** the Lean-proved `chenMargin_ge` (1/100), or the interval value (about 0.0177). Only the Lean margin counts for Part A.
2. **Its derivation,** written out in notes §50.0: the subtracted cost as a function of γ, in the same normalised units as the margin, with every constant named. State whether e^{0.03} is exact for the continuous bound or already includes slack.
3. **The discretisation loss.** The Brief 94 proof covers [x^{1/10}, x^{51/500}) by S₂ pieces at J = 697 with F₀ ≤ 1/3. Compute, as a rational bound, the cost of that covering at γ = 103/1000, and say whether it fits under the Lean margin after the existing budget (the η budget of `chenCountExp_lower_of`).

The conclusion of WS0 is one of:
- **103/1000 fits**, with the rational slack stated; go to WS1 at 103/1000.
- **103/1000 does not fit with the existing pieces,** but a finer covering (larger J, sharper F₀ bound already in the project) makes it fit; go to WS1 with that covering.
- **Neither:** state the largest rational γ₀ with denominator at most 1000 that fits, and go to WS1 at γ₀ only if γ₀ > 51/500. If γ₀ = 51/500, there is no Lean in Part A.

### WS1. Lean (only as WS0 allows)

- New file (for example `ChenCountExponent2.lean`); do not edit `ChenCountExponent.lean`.
- Define `chenCountExp2` with factors ≥ X^{γ₁} (γ₁ = 103/1000 or WS0's γ₀), prove `chenCountExp2_le_chenCountExp` for X ≥ 1 if it holds, and prove `chenCountExp2_lower` with no premises, reusing `chenCountExp_lower_of`'s structure.
- **State the constant explicitly** (vConst·(2e^γ)/D for a stated D). If K drops below half of Brief 94's, say so prominently in the report.
- Sanity anchors in a new `SanityChenExp2.lean`.
- **Scope guard.** No new margin proof, and nothing of the size of `ChenMargin.lean`. If the proof needs more than reusing and refining the Brief 94 pieces (about 600 new lines as a rough ceiling), stop, record the plan and the cost, and move to Part B.

## Part B (records only)

### WS2. Where 3/11 comes from (own commit)

From sources you can open, with page numbers:
1. **Green–Tao §6:** what exactly is attributed to whom, the theorem number, the reference entry, and any footnote. Quote under 15 words.
2. **Any opened source that derives 3/11,** or describes the method behind it. Try reasonable leads (lecture notes, surveys, later papers that cite the 3/11 form). Record each source tried and what it did or did not contain.
3. **If no opened source contains the derivation, say so.** Do not reconstruct Iwaniec's or Friedlander–Iwaniec's argument from memory and present it as theirs.

### WS3. What a 3/11 weighting would need (own commit)

Write notes §50.B as a feasibility map. Base it on WS2's sources where possible; where you reason independently, label it "our analysis, not from a source".
1. **Why the project's weights cannot reach it,** in one paragraph, citing Brief 94's obstructions.
2. **What has to change.** For each candidate ingredient, say whether the sources show it is used and why it helps:
   - a different weight (a Richert-type or other weighted sieve, a different sifting range);
   - a level of distribution above x^{1/2} for some well-factorable or bilinear remainder (and, if so, which theorem, and whether it applies to the residue class fixed by 2p + 1);
   - a different treatment of the switched sums;
   - anything else the sources name.
3. **The project's distance to each ingredient:** what is already in Lean (`linearSieve_proved`, `siegelWalfisz_proved`, the Bombieri–Vinogradov-type input, the switching machinery), and what is missing. Give a rough size for each missing piece in the units of past briefs (for example "about the size of Briefs 84–90", "one brief").
4. **A recommendation:** one of "formalisable with existing inputs, N briefs", "needs a new distribution theorem (name it), large", or "not determinable from opened sources". The decision on whether to start is Alby's.

## WS4. Records (own commits)

- Notes §50 with a one-paragraph conclusion at the top: the exponent now proved (51/500 or γ₁), and the Part B recommendation in two sentences.
- `STATUS`, `README` (one sentence at most), and `docs/corrections.md` if anything corrects an earlier record (including Brief 94's threshold, if WS0 finds it was stated against the wrong margin).
- Fidelity map: if WS1 ran, add the new declaration with the role it has in the paper (none yet, since the paper does not state it; mark it *supporting*). Regenerate the catalogue if needed.
- **Do not edit the paper.** In the report, give the sentence the reviewer should change after Theorem 41 if the exponent improved.

## WS5. Freeze

- `CHECK_EXIT:0`, including the fidelity check.
- Baseline: additions only.
- **Commit every records edit before the freeze.** Check that the freeze commit's message describes the freeze.
- The local tag `brief-95`, not pushed. Push `master` and confirm with `ls-remote`.

## Stop rules

- **Never edit a frozen file, `chenCount_lower` or `chenCountExp_lower`.**
- **Never label an inequality "proved" or "rigorous"** unless every step is bounded. Floating-point output is "evidence".
- **Never claim 3/11,** or any exponent, without a Lean theorem.
- **Lean.** If a goal resists after about six attempts, stop. Commit what compiles, push `master` (no tag), and write `review/brief-95-stall.md` with the verbatim goal. Part B still runs.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Keep LF line endings. Write nothing outside the repository except scratch files under the gitignored `tmp/`. Never read `.env`.
- Literature claims need opened sources and pages; quotations under 15 words. No posting, no emails to authors. Do not bump mathlib.

## Report

- WS0: which margin the threshold used; the exact threshold against 1/100; the discretisation cost at 103/1000; the conclusion.
- WS1: built or not; the exponent and the explicit constant; line count.
- WS2: what Green–Tao §6 says, verbatim reference; every other source tried; whether the derivation of 3/11 was found.
- WS3: the feasibility map and the recommendation.
- WS4: records, and the proposed paper sentence.
- Freeze results, commit hashes, and the local tag.
