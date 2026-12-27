# GT Track: Brief 08

The gt-brief-07 review fixes: one documentation correction, the index descriptors, and the report completion

This is a **docs-only** brief. It touches no `.lean` file, no fingerprint, no baseline and no paper. gt-brief-07's mathematics was reviewed and is accepted: the four headlines (`hlm711_theorem3`, `hlm711_theorem1`, `hlm711_proposition2`, `thm9Statement_proved`) are unconditional with standard axioms, the baseline and fingerprint registration are in order, the frozen modules are untouched, and the `gt-brief-06` Step-0 correction landed as specified. Nothing below re-opens any of that. Three defects were found in the surrounding documentation and in the report; this brief closes them.

Read `AGENTS.md` first, in particular: *Frozen means frozen*, *Honesty framing is part of the mathematics*, *Documentation conventions*, *Git discipline*, and *Cost-conscious verification*.

## What is in and out of scope

- **IN**: the `ARCHITECTURE.md` correction (Fix 1), the `docs/INDEX.md` descriptor updates (Fix 2), the completed report (Fix 3).
- **OUT, explicitly**:
  - Every `.lean` file. If a Lean docstring or module header repeats the Fix-1 error, **report it, do not edit it** (the gt-brief-07 modules are frozen; a Lean edit would also trigger the full `check.sh` cost for a comment).
  - The paper `.md` and `.docx`. Per `AGENTS.md`, paper updates are part of brief *review* and are done by the reviewer, not the executor. Do not touch `paper/`.
  - `docs/gt_711_extraction.md` and `docs/gt_dependencies.md` beyond what they already contain: their gt-brief-07 status notes are correct and additive. No edits.
  - `README.md` and `docs/STATUS.md`: this track has not updated them per brief (the README track note is gt-brief-01-era); leave them.
  - The tag `gt-brief-07` and every earlier tag: immutable, never moved, never re-created. The `gt-brief-07` tag stays local and unpushed; pushing it is the reviewer's call.

## Step 0. Foundation

1. Confirm `git status` is clean, `master` is at `f559635`, tag `gt-brief-07` resolves to `f559635`, and `origin/master` is at `670a7de`. Report the positions. If anything differs, stop and report; do not repair.
2. No Lean verification is required for this brief (docs-only, per *Cost-conscious verification*). Do **not** run `lake build` or `check.sh`. Instead, at the end, show `git diff --name-only gt-brief-07 HEAD` contains **no** `.lean`, `.txt`, `.sh`, `.js`, `.docx` file.

## T0. Housekeeping (own commit)

Commit `specs/gt-brief-08.md` unchanged.

## Fix 1. The `ARCHITECTURE.md` entry for Theorem 3 (own commit)

`lean/PsiQ2/ARCHITECTURE.md`, the paragraph for `General/HLM711Theorem3.lean`, currently reads, in its first sentence:

> `hlm711_theorem3` — a non-cyclic group of odd order with smallest prime divisor `q` satisfies the strict bound `psiRatio < 1/(q−1)` …

This is **wrong**. `Hlm711Theorem3Statement` (in `General/Statements.lean`) and `hlm711_theorem3` are for **every non-cyclic finite group**, including even order; the strict bound is uniform in `q`, including `q = 2`, where it degenerates to `psiRatio < 1`. The registration's own docstring says so ("No parity hypothesis anywhere: even-order groups are in scope"), and gt-brief-07's spec made it a binding point (WS4.2: "Theorem 3 covers even order; nothing in the proof may assume oddness"). The ARCHITECTURE sentence is a mis-description, not a mathematical error in the Lean.

Required content of the fix (wording the executor's, in the document's own style, minimal edit):

1. Replace "of odd order" with the unrestricted statement: a non-cyclic finite group, any order, `q = minFac`, strict bound `psiRatio < 1/(q−1)`.
2. State the parity point once, plainly, since it is the point a reader is most likely to get wrong: the bound holds at `q = 2` too; the odd-order specialisation (`psiRatio < 1/2`) is a separate remark-level corollary, `hlm711_corollary4`.
3. Do not touch the other four new-module paragraphs unless the check in the next item finds a further defect.
4. **Proofread the whole gt-brief-07 block of `ARCHITECTURE.md` (the five new module paragraphs) against the Lean source** — one pass, each claim against the corresponding declaration. In particular verify: the declaration names exist exactly as written; which module `hlm711_proposition2` and `hlm711_corollary4` actually live in (the entry for `Theorem1.lean` says Proposition 2 is there; confirm, and state where Corollary 4 is); that "`p ≥ 5`" in the `Theorem1` paragraph matches the case split actually used; and that nothing claims more than the statements do (no equality classification beyond Proposition 2's attainment). Fix any further inaccuracy found, listing each in the report. If a paragraph is accurate, say so.
5. Commit message states what was wrong and that this is a living document (so edited in place; not an erratum in `docs/corrections.md`, which is for frozen documents).

## Fix 2. `docs/INDEX.md` descriptors (own commit)

`docs/INDEX.md` is a living classification document and must be updated when what it describes changes. Two rows are now stale:

1. `gt_711_extraction.md` ends "**Nothing proved; documentation only.**" — true of the gt-brief-06 content, but the document now carries a dated gt-brief-07 status note marking its §5.6 gap list discharged. Extend the descriptor additively: keep the existing sentence, add one sentence recording the gt-brief-07 status note and that the gap list is discharged, without altering the document's classification.
2. `gt_dependencies.md` ends "Nothing proved; paper-level scoping." — likewise now carries status notes from gt-brief-02, 03, 04 and 07. Check the current row: if it already records the earlier notes, add only the gt-brief-07 one (the `Thm9Statement` / `q = 2` closure); if it records none of them, add one sentence covering all four. Report which case it was.

Both additions must be factual, one or two sentences, and must not use the words *new*, *novel* or *discovery* (`AGENTS.md`, discipline 4). Do not reclassify either document (confirm the existing classification column/phrase before editing and leave it as is). Do not add any other row.

## Fix 3. The report completion (no commit; delivered as the final message)

The gt-brief-07 final report omitted most of the mandated report format (gt-brief-07 spec, *Constraints and reporting*: "workstream correspondence table, deviations, honest accounting, freeze results, the axiom audits verbatim"). Deliver the missing items now, in this brief's final message. Every number must be produced from the repository by a command you show, not from memory of the earlier session.

1. **Workstream correspondence table.** One row per gt-brief-07 workstream (Step 0, T0, WS1–WS6), with the commit hash(es) from `git log gt-brief-06..gt-brief-07 --oneline`, the declarations delivered (named), and the module.
2. **Honest line accounting.** `wc -l` per new file, and the `Statements.lean` and `ObligationAuditGt07.lean` additions; then priced-versus-actual per workstream, against the spec's per-workstream estimates (WS2: 300–500, WS3: 250–450, WS4: 250–450, WS5: 400–700, WS6 attainment 50–100 and assembly 30–80) and the overall priced envelope of 1300–2300. The five new modules total 3,175 lines, which is above the overall envelope; say so, attribute the overrun by workstream, and say what drove it (the report mentioned a deterministic universe-incoherence timeout and certificate-grade arithmetic; if those are the drivers, show where the lines went; if not, say what). Do not net the overrun against anything.
3. **Deviations, each named.** At minimum: (a) Proposition 2's parametrisation (`2*(2*k+1)` against the spec's `0 < k → ¬2 ∣ k` form, same quantification; confirm this and say whether the report had flagged it); (b) the exact elaborated form of Theorem 3's `minFac` cast against the spec's `(minFac - 1 : ℚ)` (the spec's WS1 note (i) required any adjustment to be recorded; state whether one was needed, and the printed Lean form of `Hlm711Theorem3Statement`); (c) anything else that differs from the spec, including commit granularity (17 commits against the spec's "established granularity").
4. **The `n = 4` Klein boundary**, which the spec singled out as the item to handle exactly (WS5.1): state precisely how the formalization accounts for the equality case `ψ(C₂ × C₂) = 7 = (7/11)·11` — which lemma excludes it, and how it interacts with the contradiction hypothesis being strict. Cite the declaration name and file.
5. **Corollary 4.** Where it lives, its exact statement, and that it is remark-level (not a registered statement and not in the audit headline list), as the spec licensed.
6. **The axiom audits verbatim.** The `#print axioms` output for all **four** endpoints (the spec required all four, not just the headlines), copied from the existing audit output produced by `check.sh` if a cached copy exists at `lean/.lake/psiq2-axiom-audit.out`; if no cached output exists, run only `cd lean && lake env lean PsiQ2/AxiomAudit.lean | tail -12` (cheap once the build is cached; if it triggers a rebuild, stop and report instead). Do not paste the Lean headline count from memory.
7. **The freeze-gate result.** The gt-brief-07 report says "PsiQ2 integrity checks passed, EXIT=0". Locate the evidence (a saved log if any, otherwise state plainly that the log was not retained). Do **not** re-run `check.sh` for this brief; the reviewer will decide on an independent re-run.

## Reporting and finishing

- Commits: three at most (spec; Fix 1; Fix 2), in that order, each with the standard `Generated with [Devin]` trailer. The Fix-3 report is the final message, not a committed file (`AGENTS.md`: no documentation files describing your own changes).
- Tag **`gt-brief-08` created locally at the last commit, not pushed**. Master is pushed through the penultimate commit per convention. Never move or re-create any existing tag.
- Final message must contain: the Step-0 positions, the Fix-1 before/after sentences and the result of the proofread (each paragraph: accurate / corrected, with what), the Fix-2 before/after row endings, the `git diff --name-only gt-brief-07 HEAD` output, and the Fix-3 items 1–7.
- If the proofread in Fix 1.4, or any other check, finds a problem **in the Lean** (a docstring or header repeating the odd-order mis-description, a declaration that doesn't say what the docs claim), do not edit anything in `lean/`; list each occurrence with file and line, and stop at reporting. The reviewer will decide whether it warrants a separate Lean-touching brief.
