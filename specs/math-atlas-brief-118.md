# Math Atlas: Brief 118

A reproducibility and release audit. No new mathematics and no new Lean theorems. Three objectives:
1. Build from a genuinely clean checkout with `tools/build_lowmem.sh`.
2. Find out, briefly, whether the two heavy grid modules can be compiled under a lower memory ceiling by controlling the Lean process, not only by building them one at a time.
3. Audit the release candidate's theorem dependencies, and confirm that no conditional result is presented anywhere as unconditional.

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

## Why this brief

- **Brief 117's test was not from scratch.** The reviewer ran `build_lowmem.sh` on an 8 GB, 2-core Linux machine after deleting only the two grid modules' build products. It succeeded (peak about 5.1 GB used, nothing killed), but it was not a clean checkout. The builder's run was on an already-built tree.
- **The memory floor may be fixed.** Each grid module's working set includes about 3.2 GB of mapped mathlib `.olean` files. Process settings may or may not lower that. This is exploratory and **time-boxed** (WS2).
- **The release candidate states one unconditional result and one conditional one**, after a hypothesis was found false (Brief 111) and restated twice. A dependency-level audit is due before anything is shared.

## Read first

- `AGENTS.md`; notes §§71–72; `README.md` ("Building on a small machine"); `docs/RELEASE_CANDIDATE.md`; `docs/hypothesis_audit.md`; `docs/OBLIGATIONS_baseline.txt` (or its actual path); `review/independent_scoring/brief-117-scoring-results.md` (committed at T0).
- `scripts/obligation_audit.lean` and the existing `AxiomAudit.lean`: how the project already inspects declarations.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. A clean checkout plus its build needs space: **if less than 15 GB is free, skip WS1's clean build and report.** Below 5 GB, stop entirely. Delete nothing. Verify `git status`. **Push the `brief-117` tag** (at `33889bc`), and verify `master` and the tags `brief-65` to `brief-117` with `git ls-remote`. Create `brief-118` locally at the end and do not push it. Push `master` at the end.

## T0. Reviewer files (one commit, unchanged)

Commit `specs/math-atlas-brief-118.md` and `review/independent_scoring/brief-117-scoring-results.md` unchanged.

## WS0. The two wording fixes from Brief 117's scoring (own commit)

1. **`tools/gen_endpoints.py`:** the curated labels of `chenCount1394_lower` and `chenCount748_lower` say "(not stated in the paper)". Paper v62 states the first as Theorem 41 and the second in the remark after it. Fix both, and regenerate the endpoint map.
2. **`tools/build_lowmem.sh`:** the comment says "about 4.5 GB"; the measured peak working set is 6.0–6.1 GB, about 3.2 GB of it mapped mathlib files. State the measured figure and what it includes.

## WS1. A clean-checkout build (own commit, records only)

1. Clone the repository from origin into a new directory under the gitignored `tmp/` (for example `tmp/b118/clean`). Do not reuse any `.lake` directory.
2. Obtain mathlib's build cache the way the project's README says (for example `lake exe cache get`). **Never build mathlib from source.** If the cache download fails, stop WS1 and report.
3. Run `tools/build_lowmem.sh` in the clone, then `bash PsiQ2/check.sh` there. Record:
   - wall time for each phase;
   - peak memory (the same metric as Brief 117, stated);
   - disk used by the clone's `.lake`;
   - any step that needed something not in the README.
4. **Fix the README** if any step was missing or wrong, and say what changed.
5. When done, **leave the clone in place** under `tmp/` (deletion is Alby's call) and report its size.

## WS2. A lower memory ceiling: exploratory, at most about two hours (own commit, records only)

Compile `SwitchedGrid1394` alone in the clean clone under process settings, measuring peak memory for each:
- the baseline, as in WS1;
- fewer elaborator threads, through Lean's own thread setting. Confirm the option or environment variable from `lean --help` or the toolchain source at the pinned version before using it, and name your source;
- any memory-limit option Lean itself offers, with the same confirmation, and how the build fails when the limit is hit;
- `lake env lean <file>` directly, against `lake build <module>`, in case Lake adds overhead.

**Do not** change any `.lean` file, split modules, or alter mathlib. Writing a split version of a grid file is out of scope. Instead, **estimate in the notes** what splitting `SwitchedGrid1394` into k modules would do to peak memory, from the measurements, and label the estimate as such.

**Stop early** if the first two settings show that the mapped mathlib footprint dominates and nothing moves the peak by more than about 10%. Report that as the finding.

Then add what helps, if anything, to `build_lowmem.sh`, guarded so the script still works everywhere it worked before.

## WS3. Dependency and labelling audit of the release candidate (own commit)

1. **The headlines.** For each headline in `docs/RELEASE_CANDIDATE.md` (at least `chenCount1394_lower`, `chenCount1394_lower_omega`, `chenCount748_lower`, `chenCount748_lower_omega`, `chenCount1396_lower`, `siegelWalfisz_proved`, `chenCount311_lower_of_wf` and `chenCount311_lower_of_wf_omega`), produce from Lean:
   - `#print axioms`;
   - the premises in its type;
   - every `*_obligation` definition its proof term references, collected by a small metaprogram or `#print` traversal in a scratch file under `tmp/` (not committed as library code), with the status of each in the baseline.

   Expected: the unconditional headlines have no premise, and every obligation they reference is `proved`. The 3/11 headlines have exactly `wellFactorableWeights_obligation (29 / 50)` as their only premise.
2. **The text.** Every place a headline is described: `README.md`, `docs/STATUS.md`, `docs/RELEASE_CANDIDATE.md`, `docs/ENDPOINTS.md`, the paper v62 abstract, Theorems 41 and 42 and §10, and the notes' current conclusions (§§68–72). For each mention of the 3/11 count, H₂, H₁ or the refuted H, check that the conditional status is stated where the claim is made, not only nearby.
   - List each mention with a verdict.
   - Fix any overstatement in the records yourself.
   - For the paper, report it; **do not edit the paper.**
3. **The obligations.** Confirm that `docs/hypothesis_audit.md` has a row for every open obligation and every headline premise, and that the refuted `wellFactorableLevel_obligation` is described as refuted wherever it is listed.

Results go in `docs/release_audit.md`, a new file. Link it from `RELEASE_CANDIDATE.md` and check it with the doc-link checker.

## WS4. Records and freeze

- **Notes §73:** WS1 timings, WS2's finding, WS3's summary.
- `CHECK_EXIT:0` on the main tree.
- No `.lean` change, no fingerprint or baseline change.
- Commit every records edit before the freeze. The local tag `brief-118`, not pushed. Push `master` and confirm with `ls-remote`.
- **Do not edit the paper.**

## Stop rules

- **No change** to any `.lean` file in the library.
- Never build mathlib from source; never delete mathlib's cache or anything outside `tmp/` and the clone's own build products.
- If WS3 finds an unconditional headline with a premise, or one that references an open obligation, **stop and report before any other edit**.

## Constraints

- Never rebase, amend, squash or force-push. Never move a pushed tag. Keep LF line endings. Write nothing outside the repository except under the gitignored `tmp/`. Never read `.env`. Never commit any copy of a paper.
- No posting, no emails to authors. Do not bump mathlib.

## Report

- WS0: the two fixes.
- WS1: phase timings, peak memory, disk, and README changes.
- WS2: the table of settings against peak memory, the options' sources, and the finding.
- WS3: the dependency table (axioms, premises, referenced obligations with status) and the labelling table.
- Freeze results, commit hashes, the local tag, and the clone's location and size.
