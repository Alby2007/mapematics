# Math Atlas: Brief 68

Consolidation: a machine-checked obligation audit, one status page, and the groundwork for Theorem 13.2

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

Briefs 61–67 built the Bombieri–Vinogradov theorem for Λ from Koukoulopoulos (GSM 203, ch. 26), and reduced its hypotheses to two named inputs:

- `siegelWalfisz_obligation`;
- `theorem13_2_obligation`, the case k = 1, κ ∈ {0, −1} of Theorem 13.2.

On the way the library gained 19 registered `_obligation` Props, several reductions between them, one superseded registration (`typeIICharacterSum_obligation`, Brief 62) and three corrected page citations (Brief 66). The status of each obligation is currently recorded only in prose, spread over §15–§23 of a 5700-line notes file.

**This brief is consolidation, not new mathematics.** It has three goals:

1. **A machine-checked obligation audit.** For every named hypothesis in the library and every headline theorem, a Lean command reports what each theorem assumes. A committed baseline makes `check.sh` fail if that ever changes without being recorded.
2. **One short, accurate status page** (`docs/STATUS.md`): what is proved unconditionally, what is proved conditionally and on exactly which hypotheses, and which Lean declaration backs each numbered result in the paper.
3. **Groundwork for Theorem 13.2**, the next arc: the full proof extracted at the page, an inventory of what the pinned mathlib already provides, and a proposed split into briefs. **No Lean proofs toward Theorem 13.2 in this brief.**

**The honesty frame:** nothing in this brief changes what is proved. No obligation is discharged, no statement is strengthened or weakened, and no frozen statement or document is edited. Consolidation documents must describe the conditional results as conditional, name every hypothesis, and call nothing new.

## Read first

- `AGENTS.md`, `docs/INDEX.md` (which documents are frozen) and `docs/corrections.md`.
- `README.md` "Current status" and the Briefs 43–48 history, the last consolidation.
- `docs/sg_character_large_sieve.md` §15 and §19–§23 (the obligation registers).
- `paper/Sophie Germain primes and the arithmetic input.md`: **read-only**; the reviewer owns the paper.
- `lean/PsiQ2/AxiomAudit.lean` and `lean/PsiQ2/check.sh`.

Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, in Git Bash.

## Step 0. Disk space, then push the preceding state

1. **Disk space first.** During Brief 67 the drive holding the repository fell to about 5 MB free. Run `df -h .` in the repository. If less than 5 GB is free, **stop before building** and tell Alby how much is free and how large `lean/.lake` is (`du -sh lean/.lake`). Do not delete anything to make room; Alby decides.
2. Verify `git status`. Only the T0 files may be uncommitted. Push `master` (never force); if the push is rejected, stop and report.
3. **Push the `brief-67` tag** (at `3536337`), and verify `master` and the tags `brief-65` to `brief-67` with `git ls-remote`.
4. Create this brief's tag `brief-68` locally at the end and **do not push it**. Push `master` at the end.

## T0. Housekeeping (own commit)

Commit these unchanged, in one commit:

- `specs/math-atlas-brief-68.md`;
- `review/independent_scoring/brief-67-scoring-results.md`;
- the reviewer's paper update `paper/Sophie Germain primes and the arithmetic input.md` and `.docx` (Hypotheses (SW) and (T), Theorem 30).

## WS1. The obligation audit (own commits)

New file `lean/PsiQ2/Audit/ObligationAudit.lean` (or another path under `PsiQ2/` if the library layout requires; record it). It must contain no forbidden token: no `unsafe`, no `set_option`, and nothing that evaluates code at elaboration time beyond reading the environment. A `partial def` walk over `Environment` constants, as a command elaborator, is fine.

1. **The inventory.** Collect every constant in the `PsiQ2` namespace that is a named hypothesis:
   - every `def` whose name ends in `_obligation`;
   - every other `Prop`-valued `def` that appears as a premise of a headline theorem (item 2). Examples: `ChenWeightedSieveInput`, `ResidualQ2Statement`, `primeInputForThm13_2`, `RestrictionAwareSmallConductorInput`.
2. **The headline list.** Compile an explicit list of headline theorems:
   - every theorem the paper cites by name in its formalisation section (read-only);
   - every theorem the README's "Current status" names;
   - the endpoint of every brief from 61 to 67.
   Keep the list in the Lean file itself, so it is fingerprinted.
3. **The command.** For each headline theorem, report:
   - its **premises**: the binders in its type whose types are named hypotheses from item 1 (after unfolding nothing);
   - its **axioms** (as `#print axioms` gives them);
   - the named hypotheses that occur anywhere in its dependency closure (walk types and values, following theorem values as the reviewer does with `ConstantInfo.value? (allowOpaque := true)`), split into those that occur as **premises** and those that occur only as **proved statements**.

   A named hypothesis that occurs in the closure without being a premise must have a theorem in the closure whose conclusion is that hypothesis. Report any that do not. There should be none.
4. **The status of each obligation.** For every named hypothesis, the command also finds the theorems in the library whose conclusion is exactly that hypothesis, and lists their premises. That gives a machine-derived status:
   - **proved**: a theorem with no named-hypothesis premises concludes it;
   - **reduced**: theorems conclude it, but each has premises;
   - **open**: nothing concludes it.

   "Superseded" is a documentary status, not a machine one. Take it from the registers (`typeIICharacterSum_obligation` is superseded by `typeIICharacterSumCorrected_obligation`).
5. **The baseline.** Write the command's output to `lean/PsiQ2/OBLIGATIONS_baseline.txt`, sorted and stable. Add one line to `check.sh` that regenerates the output and fails if it differs from the baseline, in the style of the fingerprint check. The baseline must be regenerated deliberately whenever a later brief changes what a headline theorem assumes. Add that rule to `AGENTS.md` in one sentence. Do not weaken or remove any existing check.

**Reconcile, don't edit.** Compare the machine-derived status of every obligation with what the registers (§15–§23) and the README say. Record every disagreement in a new §24.1 of the large-sieve notes. If a frozen document is wrong, record the correction in `docs/corrections.md`. **Change no obligation, theorem or frozen document to make them agree.** If the audit finds a headline theorem assuming something the documents say it doesn't, that is a finding for the report, not something to fix silently.

## WS2. The status page (own commit)

Write `docs/STATUS.md`, at most about 300 lines, classified in `docs/INDEX.md` as living:

1. **Unconditional results**, each with its Lean name, file and one plain sentence. Include the Brun survivor lower bound (the project's only unconditional lower bound) and the sieve and large-sieve inequalities.
2. **Conditional results**, each with its Lean name and the **exact** list of named hypotheses it assumes, taken from the WS1 baseline and not from memory. Include the headline conditional Bombieri–Vinogradov theorem and its earlier forms (on `smallConductorInput_obligation`, `corollary13_4_obligation`, and then Theorem 13.2 plus Siegel–Walfisz).
3. **The obligations table**: every named hypothesis, its file, the brief that registered it, its status (machine-derived, plus "superseded" where documented), and the literature statement it records, with the **corrected** page reference.
4. **The paper map**: for every numbered theorem and lemma of the paper, the backing Lean declaration and its premises. Where the paper's wording and the Lean statement differ in substance (a hypothesis named differently, a constant, a range), list the difference in §24.2 of the notes for the reviewer. **Do not edit the paper.**
5. **What is not claimed**, in a short closing section. The Sophie Germain conjecture is open, these results are not evidence for it, and no constant downstream of Siegel–Walfisz is effective.

Also restructure the README's "Current status" into a short current-state summary that points to `docs/STATUS.md`. Move the per-brief sentences that have accumulated there into the README's history section, keeping their wording. Nothing may be lost, and nothing may become more confident than it was.

## WS3. Documentation hygiene (own commit)

1. **Links and anchors.** Write a small script (`tools/check_doc_links.py`, standard library only) that checks every relative link and file path cited in `README.md`, `docs/*.md` and `lean/PsiQ2/ARCHITECTURE.md` resolves in the repository. Fix broken links in living documents. For frozen documents, list them in §24.3 and do not edit. Run it from `check.sh` only if it is fast (under 10 seconds) and has no false positives; otherwise document how to run it.
2. **Citations.** Add a citation table to `docs/corrections.md`: every place a frozen file cites a wrong page for GSM 203, with the correct book page and the PDF index convention. Brief 66 found three; search for others with `grep -rn "p\. [0-9]"` over `docs/` and `lean/`, and check each against the page at the image.
3. **Notebook dates.** The Briefs 38–60 recheck found notebook entries dated in the future. Find them. If the notebook is living, correct them and say so in the commit message. If it is frozen, record each in `docs/corrections.md`.
4. **Scoring coverage.** List, in §24.3, which briefs have independent scoring files in `review/independent_scoring/` and which do not (expected gap: 38–60). Write no scoring files.
5. `docs/INDEX.md` classifies every new document, and `ARCHITECTURE.md` lists the new Lean file.

## WS4. Groundwork for Theorem 13.2 (own commits; no proofs)

The next arc formalises Theorem 13.2 in the case the project uses (`theorem13_2_obligation`: k = 1, κ ∈ {0, −1}). This workstream gathers what the reviewer needs to plan it. **Do not start proving it.**

1. **The proof, extracted at the page**, in a new §25 of the large-sieve notes, verbatim with book pages (PDF index = book page + 10):
   - Lemma 13.1 (the Mellin-inversion formula) and its proof;
   - Lemma 13.5 (a)–(d) and its proof (pages 138–140);
   - the proof of Theorem 13.2 (pages 136–140), step by step;
   - every result that proof cites, with statements: the smoothed Perron formula (7.3), Theorem 7.4, Exercise 8.4(c), the parts of Theorem 11.2 and Theorem 4.5 it adapts, and Example 1.6;
   - any other numbered result those cite in turn, stopping where the chain reaches material on ζ that mathlib already has (item 2).
2. **The mathlib inventory**, at the **pinned** mathlib version (do not bump it). For each item, give the exact declaration name, verified with `#check` in a scratch file that you do not commit, or record that it is absent:
   - the Riemann zeta function, its meromorphic continuation, the simple pole at s = 1 and the residue;
   - ζ(s) ≠ 0 for Re s ≥ 1;
   - analyticity or differentiability of (s − 1)ζ(s) near Re s ≥ 1;
   - bounds for ζ or its derivatives on or near Re s = 1, if any;
   - Dirichlet series (`LSeries`): convergence, derivatives, Euler products, and the link between f multiplicative and its L-series;
   - complex powers of a holomorphic function such as (s − 1)^κ F(s), for integer κ;
   - Complex.Gamma, 1/Γ and its zeros;
   - Perron's formula, Mellin inversion, or contour integrals along vertical lines;
   - Abel summation (already used in Brief 67).

   Also list what the project already has that applies: the Perron lemma (`Analytic/Perron.lean`, Brief 61) and its constant, and anything in Briefs 63–67.
3. **Simpler routes for the special case.** The project needs only k = 1, κ ∈ {0, −1}, under a hypothesis (13.1) that holds for every A. Check whether any **opened** source gives a shorter route to that case, for example an elementary convolution argument from Σ_{p≤x} f(p) log p = κx + O(x/(log x)^A) to Σ_{n≤x} f(n) ≪ x/(log x)^{A′}. Record what you find, with page references, or record that you found none. Do not rely on memory for any literature claim.
4. **A proposed plan.** Write `docs/theorem13_2_plan.md`: the proof split into 3–6 briefs, each with its inputs, its endpoint statement, its expected size and its main risk. Mark which steps need mathlib material that is absent.
   - State how each brief keeps the honesty frame (what stays conditional).
   - State whether the plan proves the registered specialisation directly or goes through a more general statement.
   - Any registered intermediate must obey the fidelity rule of Briefs 66–67.

   The reviewer will write the next brief from this plan, so be specific and conservative.

## WS5. Freeze (own commits)

`FINGERPRINT_brief68.txt` wired into `check.sh`; it may be empty of new mathematical declarations apart from the audit file's. Extend the axiom audit to any new declarations. No apostrophe-suffixed names. Then `bash PsiQ2/check.sh`, requiring `CHECK_EXIT:0` **with the new obligation-baseline check active**. Create the local tag `brief-68` (not pushed), push `master`, and confirm with `ls-remote`.

## Stop rules

- **Disk space.** Under 5 GB free at Step 0, or a build failing for lack of space: stop and report. Delete nothing.
- **Findings, not fixes.** If the audit shows a document claiming more (or less) than the Lean library proves, record it and continue. Never change a theorem, an obligation or a frozen document to remove a discrepancy.
- **Scope.** If WS4 starts to need Lean proofs, stop WS4 at the extraction and the inventory. Proving is the next brief's work.
- **Lean.** If the audit command resists after about six attempts at the same goal, stop. Commit what compiles, push `master` (no tag), and write `review/brief-68-stall.md` with the verbatim error.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`. Never edit fingerprint-pinned statements or frozen documents.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Make small green commits. Keep LF line endings. Write nothing outside the repository. Never read `.env`.
- Literature claims need opened sources; extraction is done at the page.
- Nothing is called new, novel or a discovery. No posting.
- Do not bump mathlib or any dependency.

## Out of scope

- Any proof toward Theorem 13.2 or Siegel–Walfisz.
- Editing the paper (the reviewer will do a full read at review).
- Changing any registered obligation, including the superseded one.
- Writing scoring files for past briefs.

## Report

- Step 0's disk figures.
- The audit: the inventory size, the headline list, every theorem's premises, the machine-derived status of every obligation, and **every disagreement with the documents**.
- The STATUS page's outline, and the paper-map differences for the reviewer.
- Hygiene results: broken links fixed or listed, citations found, notebook dates, and scoring coverage.
- WS4: the extracted chain, the mathlib inventory with names, any shorter route found (with sources), and the plan's brief-by-brief outline.
- Freeze results, commit hashes, and the local tag.
- Any stall, with its verbatim error.
