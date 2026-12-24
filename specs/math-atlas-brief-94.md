# Math Atlas: Brief 94

The factor-size exponent: where 1/10 comes from, what limits it, and whether anything above it (in particular 3/11) is reachable with the existing machinery

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

## Why this brief

`chenCount_lower` (Brief 93) counts primes p ∈ (X, 2X] with Ω(2p + 1) ≤ 2 and every prime factor of 2p + 1 at least X^{1/10}. The source theorem (\[3, Theorem 25.11\], as reproduced in \[17, Theorem 6\]) has every factor above t^{3/11}. This brief finds out exactly why the formalisation stops at 1/10, and whether any larger exponent is reachable without new distribution inputs.

**This is an analysis brief first.** Lean is written only if the analysis finds an improvement that the existing margin machinery can prove. A precise, rigorous "no, and here is why" is a full deliverable.

**The reviewer's hypothesis, to be tested, not assumed.**
1. 1/10 is Chen's sifting level, z = x^{1/10} in `zN` and `zChen`. Nothing in the weight excludes a factor just above z.
2. Raising z directly fails before 3/11. The lower-bound linear sieve with level D = x^{1/2−ε} needs s = log D/log z > 2, so z < x^{1/4}, and 3/11 > 1/4.
3. Keeping z = x^{1/10} and subtracting the counted p whose 2p + 1 = q·r with x^{1/10} ≤ q < x^{3/11} needs that count to be below the margin. The margin is small: `chenMargin_ge` gives 1/100 in normalised units. The count looks like a constant fraction of the main term.
4. So 3/11 needs a different weighting. If any exponent above 1/10 is reachable here, it is only slightly above.

**Hard requirements:**
- Preserve `chenCount_lower` and its fingerprint, and every frozen file.
- Do not weaken the count or change the meaning of Ω. Ω counts with multiplicity.
- **Numerical computation may guide; it may not replace a proof.** Any inequality claimed in Lean must be proved there. Any inequality claimed on paper must be derived, with interval-arithmetic or rational bounds where the claim is numerical, and labelled as such.
- Keep the Brief 93 theorem as the fallback.
- Do not claim that the literature's 3/11 has been reproduced unless a Lean theorem states it.

## Read first

- `AGENTS.md`.
- `SophieGermain/LowerBound/ChenCount.lean`, `ChenDyadic.lean`, `ChenWeight.lean` (the weight and `chenWeight2_pos_isAlmostPrime`), `ChenMargin.lean` (`chenMargin`, `chenMargin_ge`, and how the constant comparison is proved), and `SwitchedDistribution.lean` (`zN`, `yN`, `NS`).
- The η budget of `dyadic_positive`, and the switched-sum bounds (`switched_upper_normalised`).
- Paper Theorem 36 (the constant comparison, M(1/1000) ≥ 0.0118) and Theorem 37's parameters x^{1/10} and x^{997/3000}.
- Matomäki–Shao \[12\] §6 (the source of these parameters), Halberstam \[11\] (numdam, open), and the Brief 92 extraction of \[17, Theorem 6\].

Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, in Git Bash.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop before building and report; delete nothing. Verify `git status`. **Push the `brief-93` tag** (at `ce0dce5`), and verify `master` and the tags `brief-65` to `brief-93` with `git ls-remote`. Create `brief-94` locally at the end and do not push it. Push `master` at the end.

## T0. Reviewer files (one commit, unchanged)

Commit these unchanged:
- `specs/math-atlas-brief-94.md`;
- `review/independent_scoring/brief-93-scoring-results.md`;
- the paper at v50 (md and regenerated docx, already modified in the working tree).

**v50 changes Theorem 41's printed statement,** so `FIDELITY_STATEMENTS.md` becomes stale and the fidelity check fails after T0. WS5 fixes it.

## WS0. Trace the exponent (own commit, records only)

In a new §49.0 of the notes, list every place the exponent 1/10, or the sifting level z, enters the chain from `chenCount_lower` back to the definitions:
- the support (`dyadicSupport`, `P1`);
- `zN` and `zChen`;
- the weight;
- `NS_lt_zN_mul_yN_cube` (the numerology z·y³ > N);
- the main term (`V1_zChen_ge`, the linear-sieve parameter s);
- the small-prime term S₂;
- the switched sums T₀ and T₁ and their ranges;
- the exception count (`card_dyadicExc_le`, `exc_small`);
- the constant comparison (`chenMargin`).

For each, give the declaration, the role of z, and whether the inequality there is an upper limit on the exponent, a lower limit, or neither. Do the same for the second exponent, y = x^{997/3000}, since the two interact through z·y³ > N.

## WS1. The binding constraints (own commit, records only)

From WS0, state as functions of α (z = x^α) and β (y = x^β) every constraint that must hold for the argument to go through:
- the numerology α + 3β > 1;
- the linear-sieve range s = (1/2 − ε)/α > 2 for the lower bound, and the upper-bound range;
- the switched-sum ranges, where Brief 76's window convolution needs exponents in a stated range;
- the exception bound, x^{1−α} against x/(log x)²;
- the positivity of the constant comparison M(α, β) > 0.

Write each with its exact form, strict or non-strict, and its source: a Lean declaration, or a page in \[12\]. Identify which constraint binds first as α increases with β adjusted optimally. The reviewer expects the constant comparison to bind long before the s > 2 limit, but this must be found, not assumed.

## WS2. The admissible region (own commit, records only)

Derive the admissible region {(α, β)} symbolically, as far as possible.
- **The structural limits.** Derive the hard ceilings exactly: α < 1/4 from s > 2 at level 1/2, and whatever the switched-sum ranges impose.
- **The margin.** M(α, β) is an integral expression (Theorem 36). Record its definition as a function of (α, β), as the project defines `chenMargin`, and its monotonicity in α if provable. Give rigorous bounds at a small grid of points, for example α ∈ {1/10, 0.11, 0.12, 0.15}, with the best β for each. Use rational or interval bounds in the style of `ChenMargin.lean`, labelled "rigorous" only if every step is bounded, and "evidence" otherwise.
- **Conclusion:** the largest α for which positivity is rigorously established, or a rigorous proof that positivity fails at some α* > 1/10, which bounds the reachable exponent from above.

## WS3. 3/11, and the subtraction route (own commit, records only)

1. **Raising z to x^{3/11}.** Show rigorously that the current argument cannot run at α = 3/11, from WS2's structural limit, since 3/11 > 1/4.
2. **Subtracting small factors.** Keep α = 1/10. Count the p counted by `chenCountRough` with 2p + 1 = q·r and x^{1/10} ≤ q < x^{γ}, for γ = 3/11 and intermediate γ. Give an upper bound from the machinery in the project (a linear-sieve upper bound, or the S₂-type bound already used), in the same normalised units as the margin. Compare it with the margin.
   - If the bound is larger than the margin, the route fails at that γ. State the largest γ at which it succeeds, if any, rigorously or as labelled evidence.
   - If it succeeds for some γ > 1/10, that is a genuine improvement: go to WS4.
3. **Where 3/11 comes from.** From \[11\], \[12\], \[17\], or any source you can open, explain what weighting or parameters give 3/11 in the literature, and why the project's weights do not. If no opened source shows it, say so. Do not reconstruct FI's proof from memory.

## WS4. Lean, only if WS2 or WS3 finds a provable improvement

If, and only if, an exponent θ > 1/10 is shown reachable by an argument whose numerical inequalities can be proved in Lean with the existing techniques:
- define `chenCountRough_θ` in a new file;
- prove the corresponding lower bound with no premises, reusing the Brief 93 structure;
- add sanity anchors;
- keep `chenCount_lower` untouched.

**Scope guard.** If the proof would need re-proving a constant comparison of the size of `ChenMargin.lean` (about 2400 lines), do not start it here. Record the plan and the cost, and stop; it becomes a later brief at Alby's choice.

If no improvement is found, there is no Lean in this brief, apart from WS5's fidelity regeneration.

## WS5. Fidelity after T0, and records (own commits)

- **Regenerate `FIDELITY_STATEMENTS.md` against paper v50.** In `fidelity_map.tsv`, give the Theorem 41 count declarations (`chenCount_lower`, `chenCount_lower_plain`, `chenCountUpTo_lower`) the role *statement*, since v50's Theorem 41 now states the count. Re-check the Theorem 41 verdict in `docs/fidelity_audit.md` (expected: exact, with K and the X^{1/10} condition matching), and record it.
- **Notes §49:** the WS0–WS3 analysis, with a one-paragraph conclusion at the top. The conclusion states one of these: the best exponent proved (1/10, or θ if WS4 ran); the obstruction to 3/11 in one sentence; and what a route to 3/11 would need.
- **STATUS, README** (one sentence at most) and `docs/corrections.md`, if the analysis corrects any earlier record.
- **Do not edit the paper.** In the report, give the sentence for the reviewer to add after Theorem 41 on why the formal size condition is X^{1/10}.

## WS6. Freeze

- If no Lean was added beyond the fidelity regeneration, add only what the records check requires, as in Brief 92.
- `CHECK_EXIT:0`, including the fidelity check.
- **Commit every records edit before the freeze.** Check that the freeze commit's message describes the freeze; do not reuse a staged commit for something else, as happened in Brief 93.
- The local tag `brief-94`, not pushed. Push `master` and confirm with `ls-remote`.

## Stop rules

- **Never edit a frozen file or `chenCount_lower`.**
- **Never label an inequality "proved" or "rigorous"** unless every step is bounded. Floating-point output is "evidence".
- **Never claim 3/11,** or any θ, without a Lean theorem.
- **Lean.** If a goal resists after about six attempts, stop. Commit what compiles, push `master` (no tag), and write `review/brief-94-stall.md` with the verbatim goal.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Keep LF line endings. Write nothing outside the repository except scratch files under the gitignored `tmp/`. Never read `.env`.
- Literature claims need opened sources and pages. Nothing is called new. No posting. Do not bump mathlib.

## Report

- WS0: the exponent trace, summarised.
- WS1: the constraints in (α, β), and which binds first.
- WS2: the admissible region; the largest α rigorously established; any rigorous upper bound α*.
- WS3: the verdict on 3/11 by both routes; the best γ for subtraction; where 3/11 comes from in the literature, or "not found".
- WS4: built or not, and why.
- WS5: the fidelity regeneration and the Theorem 41 verdict; the proposed paper sentence.
- Freeze results, commit hashes, and the local tag.
