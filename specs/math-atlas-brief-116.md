# Math Atlas: Brief 116

Two unconditional improvements to Theorem 41, using the computations of Brief 115:
- **(A)** X^{13/94} with the **same constant K**;
- **(C)** X^{7/48} with an explicitly **smaller constant**, about 0.21·K, stated as such.

Both follow Theorem 41's route with finer per-column grids and a cover threshold closer to 1. Neither needs new analytic theory.

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

## Why this brief

Theorem 41 (`chenCount1396_lower`) counts primes p ∈ (X, 2X] with 2p + 1 having at most two prime factors, each at least X^{13/96}, with constant K = vConst·2e^γ/1600. Its grid (`SwitchedGrid1396.lean`) has 80 columns and 2,887 cells at resolution 1/400 with cover threshold 201/200.

Brief 115 (notes §70.3, interval computation, not in Lean) found, under the frozen assembly:

| Target | Grid | Cover threshold | Cells (columns) | K_c/K (= 200 × rigorous margin) |
|---|---|---|---|---|
| A: 13/94 ≈ 0.13830 | 1/750 | 1 + 10⁻⁵ | 10,038 (149) | 1.0032 |
| C: 7/48 ≈ 0.14583 | 1/750 | 1 + 10⁻⁵ | 9,504 (142) | 0.2162 |

**(A)** strictly improves Theorem 41: a larger exponent at the same K. Its slack is thin, 0.32% of the budget. **(C)** gains more exponent at a smaller constant.

**Hard requirements:**
- **Additions only.** Theorem 41 and every frozen file stay byte-identical. New results go in new files.
- **Unconditional.** No hypothesis premise. `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound`.
- **The constant is part of the statement.** (A) states exactly Theorem 41's K. (C) states an explicit rational multiple ρ·K with ρ ≤ the proved margin ratio. Nowhere is (C) described as having constant K.
- No Lean grid is hand-typed. Generate the grid files with a script, kept under `tools/`, and say which.

## Read first

- `AGENTS.md`; notes §56 (the level-½ frontier), §70 (Brief 115: routes, grids, the cost model, the cover-threshold note).
- Theorem 41's files: `ChenMargin1396.lean`, `SwitchedGrid1396.lean`, `ChenCount1396.lean`, `ChenChain1396.lean`. Also the generator used for `SwitchedGrid1396.lean` (find it under `tools/`; if it is not there, say how the file was made).
- The cover lemma: `four_mul_add_three_lt_of_tc` (`ChenNumericsGen.lean`, Brief 102) and `four_mul_add_three_lt_of` (`SwitchedMass.lean`). Check whether `_tc` already takes the threshold as a parameter. If it does, no new lemma is needed; if not, add one instance at 1 + 10⁻⁵ in a new file, copying the existing proof.
- `tmp/b115/` (Brief 115's scripts, gitignored): reuse them to produce the grid specifications and the target margins.
- How Theorem 41's assembly turns the margin c into the constant: confirm K_c = (c/(1/100))·K in doubled units from the Lean statement, and use exactly that.

Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, in Git Bash.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop before building and report; delete nothing. Verify `git status`. **Push the `brief-115` tag** (at `bf848e6`), and verify `master` and the tags `brief-65` to `brief-115` with `git ls-remote`. Create `brief-116` locally at the end and do not push it. Push `master` at the end.

## T0. Reviewer files (one commit, unchanged)

Commit these unchanged:
- `specs/math-atlas-brief-116.md`;
- `review/independent_scoring/brief-115-scoring-results.md`.

The working tree's paper (v61) was committed by Brief 115's T0, so it should not appear as modified. If it does, report it and do not commit it.

## WS0. Cover threshold and generator (own commit)

1. Settle the cover lemma at threshold 1 + 10⁻⁵, as above: reuse `_tc` if it is general, otherwise add one instance.
2. The grid generator: a script under `tools/` that emits a Lean grid file from (α, β, resolution, threshold). It must reproduce `SwitchedGrid1396.lean`'s **content** (the cells and the proved bound) when run at Theorem 41's parameters. If the existing generator does this, reuse it. Report the diff of the regenerated file against the frozen one; it need not be byte-identical, but the cell list and the bound must match.

## WS1. (A): X^{13/94} with constant K (own commit)

New files, mirroring Theorem 41's: `ChenMargin1394.lean`, `SwitchedGrid1394.lean`, `ChenCount1394.lean`, `ChenChain1394.lean`.
- **The parameters.** α = 13/94; β as Brief 115 used, or re-searched for the best rigorous margin, reported; grid 1/750; threshold 1 + 10⁻⁵.
- **The grid bound** in exact rationals, and the margin lemma `chenMargin1394_ge : 1 / 100 ≤ chenMarginGen …` in doubled units: the **same budget as Theorem 41**.
- **The headline** `chenCount1394_lower`: exactly Theorem 41's statement with `13 / 96` replaced by `13 / 94`. Also `chenCount1394_lower_omega`, and `chenCount1394_lower_named` if Theorem 41 has that form.
- **The chain.** `chenCount1394_le_chenCount1396 : 1 ≤ X → chenCount1394 X ≤ chenCount1396 X`, since a larger factor bound counts fewer primes. This shows the new theorem implies the old count's lower bound.
- **If the full budget cannot be closed** (the slack is 0.32%, and the Lean bounds on f₀, F₀ and the logarithms may lose more), try a finer grid or another β first, within about 15,000 cells. If that fails, **stop WS1 and report the best proved margin**. Do not substitute another exponent or a smaller constant for (A) without saying so; (C) covers the smaller-constant case.

## WS2. (C): X^{7/48} with constant ρ·K (own commit)

New files `ChenMargin748.lean`, `SwitchedGrid748.lean`, `ChenCount748.lean`, `ChenChain748.lean`.
- **The parameters.** α = 7/48; β reported; grid 1/750 (or finer, within about 15,000 cells, if it improves ρ cleanly); threshold 1 + 10⁻⁵.
- **The margin lemma** at budget c₇ = ρ·(1/100), with ρ a simple rational such as 21/100 or 1/5, at most the proved ratio. Report the proved margin and the ρ chosen.
- **The headline** `chenCount748_lower`: Theorem 41's statement with exponent `7 / 48` and constant `ρ * (vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600)`, with ρ written as a literal. Also `_omega`.
- **The chain.** `chenCount748_le_chenCount1394 : 1 ≤ X → chenCount748 X ≤ chenCount1394 X`. If WS1 stopped, chain to `chenCount1396` instead.

## WS3. Checks (own commit, or with WS2)

- `#print axioms` for every new headline and margin lemma: only the standard three. Add them to `AxiomAudit`.
- **A sanity file**, like the earlier `Sanity*` files: evaluate `chenCount1394` and `chenCount748` at a small X (such as 10 or 100) by `decide` or `norm_num` (not `native_decide`), and record the values.
- **Build time** of each new grid file, reported against the cost model of notes §70.3 (about 250 + 7 lines per column, 51 s for 80 columns).
- Register the new headlines in the baseline with **no premises**, and add them to the endpoint map. Add a fingerprint file for the new declarations and wire it into `check.sh`.

## WS4. Records and freeze

- **Notes §71:**
  - both results;
  - the parameters, the proved margins and ρ;
  - the cell counts and build times;
  - one paragraph stating plainly that (A) improves Theorem 41's exponent at the same constant, and that (C) trades the constant for exponent.

  Nothing is called new: this is Chen's argument at other parameters.
- **`README`, `STATUS`, `RELEASE_CANDIDATE.md`:**
  - the unconditional headline becomes `chenCount1394_lower` (if WS1 landed), with `chenCount748_lower` (C) listed beside it with its constant;
  - Theorem 41's `chenCount1396_lower` stays listed as proved;
  - the 3/11 result stays conditional on H₂, unchanged.
- **The fidelity map:** leave Theorem 41 mapped to `chenCount1396_lower` until the reviewer updates the paper; add the new declarations to §10's name list only if the tooling requires it. Report what the fidelity check says.
- `CHECK_EXIT:0`.
- Commit every records edit before the freeze. The local tag `brief-116`, not pushed. Push `master` and confirm with `ls-remote`.
- **Do not edit the paper.**

## Stop rules

- **No change** to any existing `.lean` file except `AxiomAudit.lean` (appended), the `check.sh` wiring and the obligation-audit import.
- **Never** state (C) with constant K, or (A) with a smaller constant under the name of (A).
- Stop and report if the cover lemma needs more than a copied instance, if a grid file exceeds about 3,000 lines or 10 minutes to build, or if WS1 cannot reach the full budget within about 15,000 cells.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`. No apostrophe-suffixed names.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Keep LF line endings. Write nothing outside the repository except scratch files under the gitignored `tmp/`. Never read `.env`. Never commit any copy of a paper.
- No posting, no emails to authors. Do not bump mathlib, and never build mathlib from source.

## Report

- WS0: the cover lemma (reused or added), the generator and its reproduction of Theorem 41's grid.
- WS1: the parameters, the proved margin, the headlines (`#check` printed), and the line counts and build times.
- WS2: the same, plus the proved ratio and the ρ chosen.
- WS3: axioms, sanity values, and the baseline and endpoint registration.
- Freeze results, commit hashes, and the local tag.
