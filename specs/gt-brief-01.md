# GT Track: Brief 01

Foundation — clone verification, the mission documents, and the extraction of the two unformalized dependencies

This is the first brief of the group-theory track in `maths2` (remote `mapematics-gt`). It is an **infrastructure and extraction brief: nothing is proved**. The repository is a snapshot of `mapematics` at master `c6721a0`; the Sophie Germain sieve track continues in the upstream repository and is **fossilized here** — never edited in `maths2`. Conversely the group-theory development is fossilized upstream: all group-theory work happens here. The mission of this track, per the reviewer: develop the paper *A sharp bound for sums of element orders in non-nilpotent groups of odd order* — first (a) close its last honesty gap, the two cited-but-unformalized dependencies of Corollary 2, and (b) bring the expository proof sketches to specialist standard. This brief does the foundation and the extraction that (a) begins with, per the read-before-proving discipline. The honesty frame is unchanged throughout.

## Step 0. Verify the foundation (own commit if anything must change)

1. `git status` clean; `git ls-remote origin` shows master at `c6721a0` and the upstream tags present. Nothing needs pushing — if anything does, stop and report.
2. **The clone verification**: `cd lean && lake build` green, then `bash PsiQ2/check.sh` — report `CHECK_EXIT`. Every frozen fingerprint verifying unchanged in the snapshot is exactly the evidence that the clone is sound. If the build fails for machine-local reasons (elan discovery, paths), fix the machine-local wiring only — never the library — and record what was needed.
3. `OBLIGATIONS_baseline.txt` verifies unchanged.

## T0. Housekeeping (own commit)

Commit `specs/gt-brief-01.md` unchanged. Note the namespace: this track's specs are `specs/gt-brief-NN.md` and its tags `gt-brief-NN`, disjoint from the upstream `math-atlas-brief-*` series by design.

## Workstream 1. The mission documents (own commit)

Update the repository's own frame documents to state the track's mission and the fossilization contract — this is the infrastructure that keeps two repos survivable:

1. `README.md`: a top-section note — this repository is the group-theory-paper track, forked from `mapematics` at `c6721a0`; the sieve track is a frozen snapshot here and continues upstream; the group-theory development is fossilized upstream and continues here; the brief series is `gt-brief-NN`. The rest of the README stays as the snapshot has it, since it describes the shared history accurately; the note is additive, marked with its date.
2. `AGENTS.md`: the same contract appended as a new top section — the fossilization rule, the brief namespace, the upstream relationship, and the rule that cross-pollination is manual cherry-pick only. Nothing existing is removed; the addition is marked.
3. `docs/INDEX.md`: the gt-track additions registered as they appear in this brief.

## Workstream 2. Extract [4] — the second-maximal-groups bound (own commits)

Target: Herzog–Longobardi–Maj, *The second maximal groups with respect to the sum of element orders*, J. Pure Appl. Algebra 225 (2021), arXiv:1901.09662 — download to `tmp/` and open at the relevant theorems. What Corollary 2 of the paper consumes is the bound `ψ′(G) ≤ f(q)` for non-cyclic odd-order groups with smallest prime divisor `q`, applied at `q ≥ 5` with `f` decreasing to `f(5) = 121/521`. Extract into `docs/gt_dependencies.md`:

1. **The exact statements** — verbatim, with page positions: what precisely is proved, for which class of groups, with which equality cases. Whether the bound is `f(q)` exactly, what classifies the extremal groups, and whether the result covers `q² ∣ n` or assumes coprime parts.
2. **The complete proof** — line by line in project notation, every step named with exact citations, the completeness standard of the sieve track's extraction briefs.
3. **The dependency inventory** — what the proof consumes: which of T1–T5-style tools (already machine-checked in the project), which structure theorems, which new machinery if any. Mark each consumed piece with its project status.

## Workstream 3. Extract [5] — Theorem A (own commits)

Target: Herzog–Longobardi–Maj, *Sums of element orders in groups of odd order*, Internat. J. Algebra Comput. (2021), arXiv:1905.12291 — same discipline. What Corollary 2 consumes is **Theorem A**: non-cyclic `G` of odd order `n = 3m` with `3 ∤ m` gives `ψ′(G) ≤ 85/301`, equality exactly for `(C₇ ⋊ C₃) × C_{m₁}`. Note carefully: Lemmas 2.3/2.4 of this paper are already machine-checked in the project as T1/T2/T5 — the extraction is of **Theorem A's proof itself**, its induction architecture, and exactly where the exact-division hypothesis `3 ∤ m` enters (the step whose failure at `9 ∣ n` motivated the paper's own Theorem 1). Same three deliverables: exact statements verbatim, the complete proof line by line, the dependency inventory with project statuses.

## Workstream 4. The consumption map, reuse inventory, and costing (own commit)

**Entry condition: WS2 and WS3 complete.** Decide with documented evidence:

1. **What Corollary 2 needs, exactly** — the two consumption sites typed as target statements in project notation (no Lean registration yet — this is paper-level scoping).
2. **The reuse inventory** — which pieces of the proofs already exist machine-checked (the parametric framework, T1–T5, the cyclic estimates, the Schur–Zassenhaus machinery, the AAI theorem), mapped step by step. The honest orphan/consumption accounting.
3. **The decomposition into proof briefs** — one brief or two, in which order, priced in lines with the friction named. The calibration basis: the group-theory files' own sizes and the Brief-57-style finite-algebra costs.
4. **The elementary-attack check** — standing policy: before accepting any piece needs machinery, one bounded step asking whether it is elementary or already present in disguise.
5. **The gap list, precise**: exactly what glue is missing — named lemmas, not areas.

## Workstream 5. Freeze (own commits)

1. `docs/gt_dependencies.md` registered in `docs/INDEX.md` as the track's first living extraction document; notebook-style documentation is not required — the extraction document is the deliverable.
2. Route documentation: `README.md` one accurate sentence if the state changed beyond WS1.
3. Full `check.sh`; report `CHECK_EXIT`. No Lean file is created or modified in this brief — the fingerprints must verify unchanged piecewise.
4. Push master and create tag `gt-brief-01` locally. **Do not push the tag** until the reviewer asks.

## Constraints

- **No proof of any arrangement step** — the hard gate. Understanding-by-proving is recorded as a finding, never undertaken.
- **The fossilization rule**: no edit to any sieve-track file (the `SophieGermain/` tree excepted group-theory files — the boundary is: anything the upstream track actively develops) and no edit to frozen group-theory statements. When in doubt, stop and report rather than touch.
- Every literature claim cites exact pages; sources opened and read, nothing from memory.
- Small green commits. Nothing pushed except Step 0 verification and the final master push.

## Out of scope

- All formalization — the proof briefs this one scopes.
- The expository-completion front (proof sketches to full proofs) — the next brief series, scoped separately.
- Any change to the paper itself — paper updates are reviewer-side.

## Report

Per workstream: the foundation verification results first (build, `CHECK_EXIT`, fingerprints, obligations baseline); what each source contained with exact references; the extraction completeness declaration; the reuse inventory honestly; the decomposition and costing with the friction named; the elementary-attack outcome; stalls, access problems, deviations; freeze results.

## Rules (unchanged)

- Do not post anything anywhere. No public claims, no "novel"/"new"/"discovery" wording in committed text.
- Scratch files live only inside the repository at gitignored paths (`tmp/`).
