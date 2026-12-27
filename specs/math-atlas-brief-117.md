# Math Atlas: Brief 117

Consolidation after Brief 116. Bring the records, the fidelity map and the release candidate into line with paper v62, where Theorem 41 is now the X^{13/94} count. Make the build reproducible on a small machine. Records and tooling only: no new mathematics and no new Lean theorems.

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

## Why this brief

- **The paper changed.** Paper v62 restates Theorem 41 at X^{13/94} with constant K (`chenCount1394_lower`), and mentions the X^{7/48} count with constant 21K/100 (`chenCount748_lower`) in the remark after it. The fidelity map still sends Theorem 41 to `chenCount1396_lower` (the 13/96 form), so after T0 the fidelity check will disagree with the paper.
- **The release candidate and the records** still describe the state at Brief 113 or 115 in places.
- **The build is not reproducible on a small machine.** Each of the two Brief 116 grid files needs about 4.5 GB of memory. The reviewer's 8 GB, 2-core machine killed both when Lake built them in parallel (exit 137). Built one at a time, each took about 10 minutes (618 s and 584 s). A reader with a laptop needs a documented way to build.

## Read first

- `AGENTS.md`; notes §71 (Brief 116); `docs/fidelity_audit.md`; `docs/RELEASE_CANDIDATE.md`; `docs/STATUS.md`; `README.md`; the endpoint map.
- `review/independent_scoring/brief-116-scoring-results.md` (committed at T0): the memory note and the "for the next T0" line.
- Paper v62 (committed at T0): Theorem 41, the remark after it, the remark after Theorem 42, and §10.

Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, in Git Bash.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop before building and report; delete nothing. Verify `git status`. **Push the `brief-116` tag** (at `0dccda4`), and verify `master` and the tags `brief-65` to `brief-116` with `git ls-remote`. Create `brief-117` locally at the end and do not push it. Push `master` at the end.

## T0. Reviewer files (one commit, unchanged)

Commit these unchanged:
- `specs/math-atlas-brief-117.md`;
- `review/independent_scoring/brief-116-scoring-results.md`;
- the paper at v62 (md and docx, already modified in the working tree).

## WS0. Fidelity for Theorem 41 at 13/94 (own commit)

1. **The fidelity map:**
   - Theorem 41 → `chenCount1394_lower` and `chenCount1394_lower_omega` as *statement*, with `siegelWalfisz_proved` kept for the "Hypothesis (SW) holds" clause;
   - `chenCount1396_lower`, `chenCount1394_le_chenCount1396` and `chenCount748_lower` (with its Ω form and `chenCount748_le_chenCount1394`) as *supporting*.

   Regenerate `FIDELITY_STATEMENTS.md`.
2. **`docs/fidelity_audit.md`: Theorem 41's verdict, clause by clause, against v62:**
   - "Hypothesis (SW) holds";
   - X₀ and its ineffectivity;
   - K = 2e^γc₀/1600, and c₀ against `vConst`;
   - the counted set and multiplicity;
   - the exponent 13/94;
   - "infinitely many primes with Ω(2p + 1) ≤ 2".

   Expected: exact.
3. **The remark's 7/48 sentence:** check "the count with every prime factor at least X^{7/48}, with constant 21K/100 in place of K" against `chenCount748_lower`. It is not a numbered item, so give it a line in the audit, not a fidelity row, unless the tooling requires one.
4. **Every other occurrence of 13/96, 13/94 or 7/48 in the paper** (abstract, Theorem 42's remark, §10) against the Lean. List each with a verdict. Report any mismatch for the reviewer; **do not edit the paper**.

## WS1. Building on a small machine (own commit)

1. **A script `tools/build_lowmem.sh`.** It builds the heavy grid files one at a time and then the rest:
   - `SwitchedGrid1394` and `SwitchedGrid748`;
   - any other module that needs more than about 2 GB. Measure this: report peak memory for the heaviest ten modules if you can, for example with `/usr/bin/time -v` or the platform equivalent.

   It must work in Git Bash on Windows and in a Linux shell, write nothing outside the repository, and stop on the first failure.
2. **Check whether Lake can limit parallelism** at the pinned version, for example with a jobs option or an environment variable. Name the option only if you confirmed it from `lake --help` or the Lake source at the pinned version. If one exists, the script may use it instead of building targets one by one. Report which it uses.
3. **Document it** in `README.md` (build section) and `docs/RELEASE_CANDIDATE.md`: the memory need, the script, and the timings on your machine with its core count and memory stated.
4. **Run the script** from a clean `.lake` build directory for the project's own modules only. **Do not delete or rebuild mathlib's cache:** if a clean project build would discard downloaded mathlib oleans, clean only the project's build products. Report total time and peak memory.

## WS2. Release candidate and records (own commit)

1. **`docs/RELEASE_CANDIDATE.md`, at the state of Brief 116:**
   - **unconditional:**
     - Theorem 41 at X^{13/94} with constant K (`chenCount1394_lower`);
     - the X^{7/48} count with constant (21/100)·K (`chenCount748_lower`);
     - the earlier 13/96, 1/8 and 1/10 forms, listed as implied;
   - **conditional:** Theorem 42 at X^{3/11} on `wellFactorableWeights_obligation (29/50)` (H₂), open, with the superseded forms H₁ (valid under a stronger premise) and the refuted H listed as such;
   - the open obligations, each with one line;
   - the build commands, including WS1's script;
   - the tags.
2. **`README.md`, `docs/STATUS.md`, `docs/INDEX.md`, `ARCHITECTURE`:** currency labels at Brief 116 (or Brief 117 for records), and the unconditional headline at 13/94.
3. **The endpoint map:** `chenCount1394_lower` and `chenCount748_lower` current; `chenCount1396_lower` proved and implied.
4. **Notes §72:** a short entry covering the fidelity verdict, the build script and the measured memory.

## WS3. Freeze

- No Lean change, no fingerprint change, no baseline change (unless the fidelity tooling needs a registry entry, in which case additions only).
- `CHECK_EXIT:0`, including the fidelity check against v62.
- Commit every records edit before the freeze. The local tag `brief-117`, not pushed. Push `master` and confirm with `ls-remote`.
- **Do not edit the paper.**

## Stop rules

- **No change** to any `.lean` file.
- Do not delete mathlib's cache or any file outside the project's own build products.
- If the fidelity check finds a substantive mismatch between v62 and the Lean (not wording), stop WS2 and report it first.

## Constraints

- Never rebase, amend, squash or force-push. Never move a pushed tag. Keep LF line endings. Write nothing outside the repository except scratch files under the gitignored `tmp/`. Never read `.env`. Never commit any copy of a paper.
- No posting, no emails to authors. Do not bump mathlib, and never build mathlib from source.

## Report

- T0, and the fidelity check before and after WS0.
- WS0: the Theorem 41 verdict, the 7/48 line, and the occurrence list with verdicts.
- WS1: the script, the Lake parallelism finding, peak memory per heavy module, and the total build time with machine details.
- WS2: the release-candidate summary.
- Freeze results, commit hashes, and the local tag.
