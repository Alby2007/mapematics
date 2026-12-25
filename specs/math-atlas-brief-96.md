# Math Atlas: Brief 96

What did Iwaniec do differently to get 3/11, and can that machinery work for 2p + 1?

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

## Why this brief

Briefs 94 and 95 closed the route through Chen's weights at level x^{1/2}:
- The margin stays positive to about α = 3/20 (by interval computation).
- s > 2 at level 1/2 forces α < 1/4.
- Subtraction stops at 103/1000 against the margin proved in Lean.

3/11 ≈ 0.2727 is beyond all three. Green and Tao attribute a proof of Chen's theorem for p + 2 with γ = 3/11 to Iwaniec's 1996 Rutgers course notes, which are unpublished. \[17\] reproduces \[3, Theorem 25.11\], which covers ap + b = cs and includes our case (a, b, c) = (2, 1, 1). **So the literature already claims 3/11 for 2p + 1.** The open questions for us are:
1. What mechanism gives 3/11?
2. Does each step carry over to 2p + 1?
3. What would formalising it cost?

**This is an analysis brief, records only. No Lean** beyond what the records check requires.

**What the reviewer has seen** (verify it; do not rely on it):
- A Berkeley/Columbia seminar note, "Chen's Theorem" (R. Baxter, 2024, `math.berkeley.edu/~avizeff/additive/talk_19.pdf`). Its theorem numbering looks like Nathanson's Chapter 10, which Springer's abstract says is based on Iwaniec's unpublished notes and lectures.
  - It sets z = N^{1/8} and y = N^{1/3}, and uses Bombieri–Vinogradov.
  - 3/11 does not appear in it.
  - If that note does follow Nathanson, Iwaniec's lecture route sifts at 1/8 at level 1/2. That is consistent with Brief 94's margin staying positive past 1/8, and it does not give 3/11.
- Bordignon–Johnston–Starichkova (arXiv 2207.09452), drawing on Nathanson and Yamada, also uses z = N^{1/8}.
- **A hypothesis, the reviewer's own guess, to be tested and not assumed:** 3/11 comes from a level of distribution above x^{1/2}, for well-factorable sieve weights. The ingredients would be Iwaniec's well-factorable remainder for the linear sieve (Acta Arith. 37 (1980)) together with a Bombieri–Friedlander–Iwaniec type theorem for a fixed residue class. With level x^{4/7}, z = x^{3/11} gives s = (4/7)/(3/11) = 44/21 > 2. This is numerology only.

**Hard requirements:**
- No Lean changes to existing files. Every frozen file, `chenCount_lower`, `chenCountExp_lower` and `chenCountExp2_lower` untouched.
- **Opened sources only, with pages.** Quotations under 15 words.
- **Do not reconstruct Iwaniec's or Friedlander–Iwaniec's argument from memory and attribute it to them.** Your own reasoning is labelled "our analysis, not from a source".
- **Numerical results:** interval computation is "rigorous by interval computation"; floating point is "evidence". Nothing outside Lean is called a Lean result.
- Nothing is called new. No posting, no emails to authors.

## Read first

- `AGENTS.md`; notes §§49–50; `tools/chen_exponent/` (`margin_interval.py`, `run_interval.py`).
- `SwitchedDistribution.lean`, `ChenMargin.lean`, and the statements of `linearSieve_proved` and `siegelWalfisz_proved` and the Bombieri–Vinogradov-type input, for what level the project actually has, and for which kind of remainder (any weights, or only the sieve's own).

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop before building and report; delete nothing. Verify `git status`. **Push the `brief-95` tag** (at `e9f020a`), and verify `master` and the tags `brief-65` to `brief-95` with `git ls-remote`. Create `brief-96` locally at the end and do not push it. Push `master` at the end.

## T0. Reviewer files (one commit, unchanged)

Commit these unchanged:
- `specs/math-atlas-brief-96.md`;
- `review/independent_scoring/brief-95-scoring-results.md`;
- the paper at v52 (md and docx, already modified in the working tree).

v52 changes only Theorem 41's closing remark, §10 (it adds `chenCountExp2_lower`, already mapped in Brief 95) and the references (it adds \[18\] Green–Tao). The fidelity check should pass after T0; if not, fix the catalogue in WS5, not the paper.

## WS0. Confirm reference 18 (own commit, records only)

The reviewer added \[18\] B. Green and T. Tao, "Restriction theory of the Selberg sieve, with applications", J. Théor. Nombres Bordeaux 18 (2006), 147–187, from memory. Check it against an opened page (journal site, arXiv listing with journal reference, or MathSciNet-equivalent public record). If it is wrong, write the correct entry in `docs/corrections.md` and in the report for the reviewer to apply. Do not edit the paper.

## WS1. The expositions, tabulated (own commit)

Open as many of these as you can, and any others you find:
- the seminar note above;
- Bordignon–Johnston–Starichkova, arXiv 2207.09452;
- Motohashi, *Sieve methods and prime number theory*, TIFR Lectures 72 (open at `mathweb.tifr.res.in`). Its final chapter proves Chen's theorem; check the number;
- Tao's 254A notes, Supplement 5 on Chen's theorem (blog);
- Halberstam, "A proof of Chen's theorem", Astérisque 24–25 (1975), if open;
- the Matomäki–Shao appendix (arXiv 1512.03213, Appendix A). It uses the well-factorable linear sieve with z = x^{1/10};
- any source that states a Chen-type theorem with factors above p^{θ} for θ > 1/8.

For each source, record in notes §51.1, with pages:
- z, y and the sieve level D;
- the remainder used (Bombieri–Vinogradov for the sieve's own remainder, Iwaniec's well-factorable form, or a level above 1/2, and from which theorem);
- the form of the weight;
- the factor-size conclusion, if the source states one;
- whether 3/11 appears.

**Record every source tried, including those you could not open.**

## WS2. Testing mechanisms for 3/11 (own commit)

Extend `tools/chen_exponent/` with a level parameter θ, which is currently fixed at θ ≤ 1/2. Allow separate levels for the lower-bound sieve, the upper-bound sieve and the switched sums, since a source may raise only some of them. Then:
1. **Reproduce Brief 94's numbers** at θ = 1/2 exactly, as a regression check.
2. **The 1/8 route:** at θ = 1/2, rigorous interval bounds on the margin at α = 1/8 with y = 1/3 (the seminar note's parameters) and with the project's best β. This tells us whether X^{1/8} is reachable with the project's existing inputs, needing only a new margin proof.
3. **The level hypothesis:** for θ ∈ {4/7, 3/5, and any level an opened source names}, find the largest α with a positive margin, rigorous where you can bound every step. Does some combination of levels reach α = 3/11 with these weights? Also try Chen's weight with y adjusted. State exactly which levels you raised.
4. **Other mechanisms** that WS1's sources suggest (a different weight, a switching argument for the small factors). Test any that can be put in the same framework; describe the rest.

**Conclusion:** one of these.
- "3/11 is reached by mechanism M, at levels (θ₁, θ₂, θ₃)", with the rigour label.
- "No mechanism tested reaches 3/11", with the best α for each.
- "A source shows the mechanism", with the page.

## WS3. Does it carry over to 2p + 1? (own commit)

For each ingredient that WS2 needs:
- **The residue class.** In the p + 2 problem, d | p + 2 means p ≡ −2 (mod d), a fixed integer residue. In ours, d | 2p + 1 means 2p ≡ −1 (mod d), a fixed residue for the sequence {2p}, or p ≡ −2̄ (mod d), which is not a fixed integer. State which form each theorem needs, from its statement in an opened source. Say whether the 2p + 1 case follows by a change of variable, needs a re-proof, or is unclear.
- **The singular series and local factors:** the change from (p, p + 2) to (p, 2p + 1). The project already handles this at level 1/2; say what, if anything, changes at a higher level.
- **The switched sums** (Chen's reversal of roles) for 2p + 1, at the higher level, if WS2 needs it.
- **What [17] and [3, Thm 25.11] imply.** They claim 3/11 for (2, 1, 1). Record exactly what \[17\] says about its source and hypotheses (Brief 92 extracted this). Do not treat the claim as a proof of any step.

## WS4. Cost map and recommendation (own commit)

Notes §51.4. For each route found, list the missing pieces, what the project already has in Lean, and a size in units of past briefs, for example "about the size of `ChenMargin.lean`" or "larger than the Bombieri–Vinogradov and Siegel arcs together":
- **Route 1/8**, if WS2.2 is positive: a new margin proof at α = 1/8, with no new analytic input.
- **Route 3/11:** whatever WS2 and WS3 identify.
- **Any intermediate exponent** reachable with a single new input.

End with a recommendation ranked by gain against cost. The decision is Alby's.

## WS5. Records and freeze

- Notes §51, with a one-paragraph conclusion at the top answering the brief's two questions.
- `STATUS`, `README` (one sentence at most); `docs/corrections.md` if anything corrects an earlier record.
- `CHECK_EXIT:0`, including the fidelity check. Baseline: additions only, if anything.
- Commit every records edit before the freeze. Check that the freeze commit's message describes the freeze.
- The local tag `brief-96`, not pushed. Push `master` and confirm with `ls-remote`.
- **Do not edit the paper.** In the report, propose any paper sentence for the reviewer.

## Stop rules

- No Lean changes to existing files. **No claim that 3/11, or 1/8, is proved.**
- Never label an inequality "rigorous" unless every step is bounded.
- If no opened source shows the mechanism, the honest answer is "not determined from opened sources", together with WS2's tested hypotheses. That is a full deliverable.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Keep LF line endings. Write nothing outside the repository except scratch files under the gitignored `tmp/`. Never read `.env`.
- Do not bump mathlib.

## Report

- WS0: reference 18, confirmed or corrected.
- WS1: the table of expositions (z, y, D, remainder, conclusion, whether 3/11 appears), and the sources not opened.
- WS2: the regression; the 1/8 verdict; the levels needed for 3/11, if any; the rigour labels.
- WS3: the residue-class analysis for 2p + 1, ingredient by ingredient.
- WS4: the cost map and ranked recommendation.
- Freeze results, commit hashes, and the local tag.
