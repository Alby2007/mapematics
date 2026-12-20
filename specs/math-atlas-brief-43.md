# Math Atlas: Brief 43

Consolidation: push Brief 42, the stale-text cleanup, and the paper brought up to date with Briefs 38–42

This brief contains **no new mathematics and no Lean changes**. It is a push, a documentation clean-up and an update of one paper draft, all against facts that are already proved and committed.

## Step 0. Push Brief 42 (do this first, own step, no code changes)

Brief 42 is complete and reviewed, but `master` is 7 commits ahead of `origin` and the tag `brief-42` exists only locally.

1. Check `git status` is clean, and `git log --oneline origin/master..master` lists exactly the seven Brief 42 commits (`18ccc50` … `1c39c8e`).
2. `git push origin master` (a normal push; never force).
3. `git push origin brief-42` (the tag, pointing at `1c39c8e`).
4. Verify with `git ls-remote origin refs/heads/master refs/tags/brief-42` that the remote `master` equals your local `master` and that the remote tag resolves (peeling an annotated tag if necessary) to `1c39c8e`.
5. Report the two hashes. If any push is rejected, stop and report. Do not rebase, amend or force anything.

For this brief's own tag `brief-43`: create it locally at the end, **do not push** it until the reviewer asks.

## T0. Housekeeping (own commit)

Commit `specs/math-atlas-brief-43.md` unchanged.

## Step 1. Stale-text cleanup (own commit)

Documentation only; no content changes beyond fixing text that is now wrong.

1. `README.md`, directory table (around line 421): `specs/ ... including the current Brief 41 plan`. Update to the current brief (43 once committed).
2. Search the whole repository's documentation for any other statement that names an out-of-date "current" brief, tag, constant or fingerprint range, and fix it. At minimum check: `README.md`, `docs/sophie_germain_notebook.md`, `docs/mathlib_readiness.md` (it describes the Brief 36 denominator material and may be behind), `lean/PsiQ2/ARCHITECTURE.md` (does it list the Sophie Germain sieve files? Brief 38 found that it did not; confirm, and if it still does not, add a short section naming the `SophieGermain/` modules by role, listed from the directory and not from memory), and every `docs/sg_*.md` note. Report every edit, with the old and new text.
3. Do **not** edit the frozen historical briefs (`specs/*.md`), the review documents (`review/**`), or the independent scoring files.
4. Keep any tables you touch in the spaced-pipe style already used (markdownlint MD060).

## Step 2. A verified fact sheet for the paper (own commit)

Before touching the paper, collect every number and name it will state, each verified by a command and not copied from a report or a brief. Write `docs/sg_paper_facts.md` containing, for each item, the value and **how it was verified** (the command or Lean line, so the reviewer can rerun it).

1. **Public endpoints.** Every public `piSG_le_*` theorem with its constant and range, with its statement confirmed by `#check` (use a scratch Lean file inside the repository under `lean/.lake/scratch`, or the existing audit output). Separate: all-range endpoints (valid for every `x ≥ 2`), threshold endpoints, and supporting lemmas. Mark which are superseded by a better constant at the same threshold. Include at least: `piSG_le_46_of_two_le`, `piSG_le_50_of_two_le`, `piSG_le_55_of_two_le`, `piSG_le_59_of_two_le`, `piSG_le_60_of_two_le`, `piSG_le_64_of_two_le`, `piSG_le_70_of_two_le`, `piSG_le_80_of_two_le`, `piSG_le_84_of_two_le`, `piSG_le_100_of_two_le`, `piSG_le_110_of_two_le`, `piSG_le_150_of_two_le`, `piSG_le_200_of_two_le`, `piSG_le_20000_of_two_le`, and the threshold endpoints (`…_28_of_two_pow99_le`, `…_28_of_two_pow160_le_family`, `…_30_of_two_pow99_le`, `…_40_of_two_pow99_le`, `…_48_of_two_pow99_le`, `…_40_of_two_pow128_le`, `…_40_of_two_pow160_le`, `…_28_of_two_pow160_le`, `…_30_of_two_pow256_le`, `…_24_of_two_pow512_le`, `…_20_of_two_pow1024_le`, and any others in the notebook's constants table).
2. **The proved denominator and remainder statements, verbatim from Lean.** `truncatedSelbergDenominator_ge_log_sq_div_four` (Brief 36), `truncatedSelbergDenominator_ge_refined` (Brief 39, with the numerical values of `f1` and `f0` from the Lean definitions `strip2f1`, `strip2f0`), `truncatedSelbergDenominator_ge_family` and `truncatedSelbergDenominator_ge_family_closed` (Brief 42, with `famC1`, `famC0` and the floor correction), and `sum_squarefree_six_pow_primeFactors_card_le_refined` (Brief 40, with `Q₆`). For each, give the exact range of validity.
3. **The all-range covers.** For `piSG_le_46_of_two_le`: the small-range bound used, the cutover, each fixed piece `(k; a, b)`, its constant, the worst piece. For `piSG_le_28_of_two_pow99_le`: the same. Take the values from the Lean source (`AllX42.lean`, `RefinedTail42.lean`, `RefinedInterval42.lean`) and from the committed data files, and say which.
4. **The small-range bounds.** Residues and densities for `piSG_le_tenth_add` (30), `piSG_le_fourteenth_add` (210: the 15 admissible residues, the density `1/14`, the additive constant `79/14`).
5. **Dependency closure.** Run `scripts/sg_closure_check.lean` and record the project-constant count and total count for `piSG_le_46_of_two_le` and for `piSG_le_100_of_two_le`, with the forbidden-name result. The current paper states "421 declarations of the project, all in the folder SophieGermain" for the 100 endpoint; that is Brief 37's figure and is now outdated.
6. **Provenance.** The tag hashes for `brief-36` … `brief-42` (from `git rev-parse`), the Lean toolchain and mathlib revision (from `lean-toolchain` and `lake-manifest.json`), the number of fingerprint baselines, and the licence note for `SelbergOptimal.lean` (from `THIRD_PARTY_NOTICES.md`).
7. **The paper's own numerical remarks.** The current paper makes several statements that depend on the denominator or the method's limit. For each, say whether it is still correct as written, and what the correct updated value or sentence is, supported by a committed source (a script output, a Lean theorem, or a doc):
   - "At `R = 2^27`, `D(z, R)` is 175.7 against the proved lower bound 97.3" (recompute the proved lower bound at `k = 27` from the Brief 42 closed form and from the Brief 39 refined form; the exact `D` from `data/` or the study scripts);
   - "With the method as it stands, the constant cannot be brought much below 90" (this is false now; find what the committed ladder and family notes support instead, for example the ceilings stated in `docs/sg_loss_ladder.md` and `docs/sg_family_bound.md`, quoted with their source);
   - "the method cannot go below `8C_SG ≈ 10.6`" (check that the argument given for it is still what the paper says it is, and leave it unchanged if so).
8. Anything else you find the paper states about the Sophie Germain track that depends on Briefs 38–42.

## Step 3. Update the paper draft (own commit per file)

The file is `paper/Sophie Germain primes and the arithmetic input.md`. It is the author's draft; the update must be conservative and must be checked against the fact sheet.

**Rules for the edit.**

1. **Every number, constant, range, declaration name and tag in the new text must appear in `docs/sg_paper_facts.md`.** If it is not there, either add it with its verification or do not state it.
2. **Keep the paper's structure.** Section numbers 1–10 stay. All existing numbered results (Theorems 1, 2, 6, 8, 9, 11, 13; Propositions 3, 4, 7; Lemma 5; Corollaries 10, 12) stay, with every statement that is still true unchanged. Where a result is strengthened or superseded, keep the older statement if it is still true and add the new one beside it. Report a mapping table (old statement → new text) in your summary.
3. **Section 6 (explicit constants) is the main edit.** Add the following, in the paper's existing style (statement, then a proof sketch, then the remark on what is formalised):
   - the refined denominator with the exact local factors at 2 and 3 (Brief 39) and the family bound (Brief 42): state `D(z, R) ≥ …` in the proved form, with the one-line reason (the factor at 3 is `3` against `9/4`; `rad(2^a 3^b m) ≤ 2^{[a≥1]} 3^{[b≥1]} m`, so the powers of 2 and 3 cost nothing; the weights `1, 1, 2, 2`);
   - the sharper divisor remainder `Σ_{d ≤ y, sqfree} 6^{ω(d)} ≤ y·Q₆(log y)` (Brief 40), with the way `1/5!` is restored in one sentence;
   - the all-range corollary with the new constants (46 as the headline, and the earlier ones as consequences), with the small-range count `x/14 + 79/14` (mod 210) replacing `x/10 + 6` as the base, and the new cover table;
   - the threshold constants, **updated**: the best constant at each threshold, noting where an older row is superseded. The Brief 38 and 40 rows (28 at `2^160`, 28 at `2^99`) belong here.
4. **Update, do not delete, the statements the fact sheet marks as outdated** (Step 2 item 7): the "cannot be brought much below 90" sentence, the `R = 2^27` comparison, the closure count in Section 9, and any constant quoted in the Abstract or the Introduction (the Abstract currently quotes 100, 40 and 20).
5. **Section 9 (formal verification).** Update the tag (the paper currently says `brief-37`) to the tag of the final committed state, the list of main declarations (add the new ones, with the declaration names exactly as in Lean), and the dependency-closure paragraph (use the fact sheet's numbers).
6. **Tone and claims.** Upper bounds only. Nothing is called new, novel or a discovery; the paper already says "These upper bounds are classical; the contribution here is a complete formalisation in Lean 4 with mathlib, with explicit constants" and that stays. Do not add any claim about lower bounds, infinitude of Sophie Germain primes, or comparison with the literature beyond what the paper already cites. The author line, the "Draft, December 2026. Not yet reviewed by specialists." note and Section 10 ("Use of AI") stay as they are, except that you may extend Section 10 by one sentence if the fact is accurate that Devin agents wrote the further formalisation of Briefs 38–42 (the reviewer will decide on the wording; flag it, do not invent it).
7. **No new mathematics in the paper.** If the proof sketch of a new statement needs an argument you cannot extract from the Lean source or the committed notes, write what the formalisation shows (the chain of declarations) and flag the gap in your summary. Do not invent an argument.
8. **References.** Do not add references.

**The docx.** The paper has a `.docx` next to the `.md`. `paper/export_docx.js` is hard-wired to `paper/report.md`; it cannot produce the Sophie Germain docx, and it does not handle the `<sub>`/`<sup>` tags the draft uses. To regenerate the docx:

- add a **new** script `paper/export_docx_sg.js` (do not change the behaviour of `export_docx.js`), using the `docx` package already in `paper/node_modules`, handling headings, paragraphs, blockquotes, bullet lists, tables, bold, italic, inline code and `<sub>`/`<sup>`;
- write `paper/Sophie Germain primes and the arithmetic input.docx`;
- verify the result by unzipping it and comparing the extracted text to the `.md` (every paragraph and every table cell present; no raw `<sub>` tags left; no lost lines), and report the check;
- if you cannot make the export faithful, **do not commit a degraded docx**. Leave the old `.docx` unchanged, say so, and the reviewer will produce it.

Do not touch `paper/Sharp bound sums of element orders odd order.md`/`.docx` or `paper/report.*`.

## Step 4. Freeze (own commit)

- Nothing in `lean/` changes, so no fingerprint is added. Run `bash lean/PsiQ2/check.sh` at the end of the brief and report that it still passes; confirm `git diff brief-42 HEAD -- lean` is empty.
- Confirm that no declaration name quoted in the paper is missing from the Lean source (grep each one).

## Constraints (unchanged where they apply)

1. Fingerprint baselines stay identical; there is no new baseline.
2. No change to any file under `lean/` (including `AxiomAudit.lean` and `check.sh`).
3. Never rebase, squash, amend or force-push anything already pushed. Never move a pushed tag. Small commits.
4. No new external code, no new dependencies (the docx script uses only the already-installed `docx` package).
5. **Do not create files outside the repository, including in the system temp folder.** Scratch files go in `lean/.lake/scratch` (gitignored) or nowhere.

## Out of scope

- Any Lean change, any new theorem or constant, any new numerical study.
- The group-theory paper, `report.md`, and the frozen briefs and review files.
- Posting, submission, mathlib PRs, or contacting anyone. Alby decides and posts.

## Report

Step 0 with the two hashes. Step 1: every edit, old text and new text. Step 2: `docs/sg_paper_facts.md`, and which of the paper's existing statements were outdated. Step 3: the old → new mapping table for the paper, the list of every number in the new text with its fact-sheet entry, the docx verification (or the statement that the docx was left unchanged), and every gap you flagged. Step 4: the `check.sh` result and the empty-diff confirmation. The tag `brief-43` (created locally, not pushed).

## Rules (unchanged)

- No secrets in commits (scan for `ANTHROPIC_API_KEY=`, `cog_`, `ghp_`, `apk_`).
- Nothing is called new, novel or a discovery. No mathlib PRs, Zulip posts, emails to authors, or other posting. Alby decides and posts.
