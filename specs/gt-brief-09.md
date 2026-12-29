# GT Track: Brief 09

The paper to specialist standard: a step-by-step audit of every proof against the Lean development and the cited sources, and the expansion of the proof sketches

The mission of this track (`AGENTS.md`, contract item 4) has two halves. The first, closing the honesty gap of Corollary 2, is done and frozen through gt-brief-07 (review fixes in gt-brief-08). This brief starts the second half: **bringing the expository proof sketches of the paper to specialist standard.** The paper is *A sharp bound for sums of element orders in non-nilpotent groups of odd order* (`paper/Sharp bound sums of element orders odd order.md`).

This is a **paper-and-documentation brief. No `.lean` file is touched, no fingerprint or baseline changes.** Per `AGENTS.md` (*Cost-conscious verification*), no Lean build is required; do not run `lake build` or `check.sh`. The Lean development is the **ground truth being audited against**, not a deliverable.

Read `AGENTS.md` first, in particular: *Frozen means frozen*, *Honesty framing is part of the mathematics*, *Literature claims require opened sources*, *Documentation conventions* (the paper `.md` is the source; the `.docx` is generated, and regeneration and circulation versioning are the **reviewer's** job on acceptance — do not regenerate or version it).

## What "specialist standard" means here (the acceptance test)

A specialist in finite group theory, reading a proof in the paper, must be able to follow every inference without reconstructing missing steps, and must be able to trust that every cited result is stated as in its source. Concretely, a proof meets the standard when:

1. every inequality is either displayed with the exact comparison that proves it, or reduced to a stated elementary fact; no step is justified by "one checks", "it follows", "a polynomial inequality shows" or "after substituting … every coefficient is positive" **without the polynomial or the comparison displayed**;
2. every cited result is quoted in the exact form the proof uses, with the correct reference and numbering, **verified against the opened source** (discipline 5);
3. every sentence about formalisation is accurate to the declaration it names (the Lean statement is what is claimed, no more, no less);
4. what is **not** proved in the paper, or not formalised, is stated at the point where it is used.

## What is in and out of scope

- **IN**: Sections 1–5 of the paper (the statements, the tools, the proof of Theorem 1, the equality case, the extensions to other `q`, Theorems 5–11, Lemmas 6 and 6′, Corollary 10, and the "What is proved and what is open" discussion), and Section 6's accuracy only as in the audit of item (3) above.
- **OUT, explicitly**:
  - Every `.lean` file, every fingerprint file, `OBLIGATIONS_baseline.txt`, `check.sh`. If the audit finds that a Lean statement does not match what the paper says it formalises, **report it, do not edit the Lean**; the reviewer will decide whether it needs a Lean-touching brief.
  - Section 7 ("How the result was found") and Section 8 (AI use and acknowledgements): untouched.
  - The abstract and title, except where the audit proves a sentence inaccurate; then report and propose, do not silently rewrite.
  - Any mathematical **strengthening or new result**. This brief expands existing arguments; it does not extend the theorems. Do not describe anything as new, novel, or a discovery.
  - The `.docx` (regenerate nothing), `README.md`, `docs/STATUS.md`.
  - Frozen documents (see `docs/INDEX.md`) and every existing tag.

## Step 0. Foundation

1. Confirm `git status` is clean; report `HEAD`, the position of `origin/master`, and that tags `gt-brief-07`, `gt-brief-08` exist (local). Do not push anything and do not move any tag.
2. Open and keep, as the audit's sources: the paper `.md` in full; `lean/PsiQ2/ARCHITECTURE.md`; `docs/gt_dependencies.md` and `docs/gt_711_extraction.md` (they already map [4], [5] and [2] line by line and are the starting inventory, to be **verified, not trusted** — the gt-brief-01 review caught wrong-file attributions and omitted intermediate lemmas in exactly this kind of map).
3. Source access: attempt to open each of the paper's references [1]–[7] (arXiv where available, `https://arxiv.org/abs/<id>`; [4] arXiv:1901.09662, [5] arXiv:1905.12291, [2] arXiv:1610.03669, [7] arXiv:1903.09744). For any source that cannot be opened (e.g. [1], [3], [6] if not on arXiv), mark it **UNVERIFIED** in the audit and the report; do **not** quote from memory and do **not** edit the paper's citation of it on memory.

## T0. Housekeeping (own commit)

Commit `specs/gt-brief-09.md` unchanged.

## Workstream 1. The proof-to-Lean audit (own commits)

Deliverable: `docs/gt_paper_audit.md`, a **brief working document** (add its row to `docs/INDEX.md`, same pass; classify it as the other brief working documents are classified there, and say what it is: the claim-level map between the paper's proofs, the Lean declarations, and the cited sources).

For **every** displayed result in Sections 1–5 — Theorem 1, Corollary 2, Theorem 3, each tool (T1)–(T5), the computation (2.1), Steps 1–4 and substeps (4a), (4b) of the proof of Theorem 1, the equality-case proof, Theorem 5, Lemma 6, Theorem 7, the General-`q` development (the constants `T(q)`, `τ(q)`, `c(q)`, Step 1′), Lemma 6′, Theorem 8, Theorem 9 with (IC) and (NT), Corollary 10, the "which family attains" paragraph, Theorem 11 parts (1)–(3), and the valuation arguments — one row stating:

| Paper claim (with section) | Lean declaration(s), file | Match | Notes |

The **Match** column takes exactly one of: `exact` (the Lean statement is the paper claim), `reformulated` (same mathematics, different packaging; say how), `weaker in Lean` / `stronger in Lean` (say precisely), `not formalised` (say whether it is a computer check, a cited input, or an expository remark), or `unverified`. Rules:

- Names must be looked up in the repository (`grep` the declaration), not recalled from the paper's Section 6 or from `ARCHITECTURE.md`. **Verify the module** each declaration lives in.
- For every step of the Theorem-1 proof (Steps 1–4, (4a), (4b)), identify the Lean lemma(s) that carry that inference, not only the final theorem. A step with no identifiable corresponding lemma is recorded as such; do not invent a correspondence.
- For each computer-search claim (the (IC) check to `10^8`, the winner computations to `10^7`, the tie searches, the `91%` figure), record where the computation lives (a script under `scripts/`, a data file) or that it does not, and whether Lean covers it (the paper says Lean covers `q ≤ 10^4` for (IC); verify against the declaration, e.g. `generalQ_sharp_of_le_10000`). **Do not recompute** the large searches; record provenance. If a quoted number cannot be traced to a script or a recorded output in the repository, mark it **UNTRACED** and report it; do not remove or alter the number in the paper.
- Any place where Section 6 of the paper claims a declaration or a tag the repository does not bear out is a defect to report with its file and line.

Commit granularity: the document in stages (Sections 1–3; Section 4–5 families; computations and provenance), each its own commit.

## Workstream 2. The citation audit (own commit)

Added to the same document as a second table, one row per quoted tool and per attribution in the paper: (T1) [5, Lemma 2.3(4)], (T2) [5, Lemma 2.3(6)], (T3) [1], (T4) [3, Theorem 3.1], (T5) [5, Lemma 2.4], the statements attributed to [4] (the `f(q)` bound, Theorem numbering), [5] (Theorem A, parts (1) and (2), Corollaries B and C, Proposition D/E as the paper refers to them), [2] (the `7/11` theorem), and [7] (the `13/21` criterion), and the opening sentence of the introduction.

For each: the exact statement in the opened source (quote it, with page or arXiv location), whether the paper's quoted form matches it, and any difference (hypotheses dropped, parameters renamed, numbering that has changed between the arXiv and the journal versions). **Where the paper's citation or quoted form is wrong, do not silently correct it in the paper** — list each in the audit with the evidence, and make the correction in Workstream 3 as its own commit, marked as a citation correction in the commit message, so the reviewer can see every such change separately. For an UNVERIFIED source, record that and leave the paper's text unchanged.

## Workstream 3. Expanding the sketches (own commits, one result per commit)

Edit **only** `paper/Sharp bound sums of element orders odd order.md`, in the paper's own style (numbered results kept in sequence, no renumbering of existing theorems; new displayed formulas inline in the established LaTeX-free unicode/HTML style the file uses). Targets, in priority order:

1. **The proof sketches of Sections 4–5**: Theorem 5, Lemma 6, Lemma 6′, Theorem 8, Theorem 9, Theorem 11 — each currently labelled "proof sketch" or reduced to a one-paragraph outline. For each, produce the full argument at the acceptance standard above, using the Lean development (the audited declarations) as the reference for *which inequalities are used and in what order*, and the audit table for the correspondence. A "proof sketch" label may be removed only when the argument is complete at that standard; where a step cannot be completed from what is in the repository and the sources, leave the label and say precisely what the missing step is.
2. **The displayed-polynomial claims**: wherever the paper says that a polynomial has all coefficients positive after a substitution (Theorem 5's `4q^6 + 9q^5 − 12q^4 + 20q^3 − 4q^2 − 3`, Theorem 9's `k = t+1`, `q = 2k+2+s`, Theorem 11(3)'s substitutions, and any other), **display the substituted polynomial explicitly** with its coefficients, computed (not by hand) with an exact computer algebra check; state the check in the audit (script or command and output). The expanded polynomial in the paper must be reproduced exactly by the check; if it is not, that is a **stop-and-report**, not a silent fix.
3. **The proof of Theorem 1, Steps 1–4**: confirm each numeric step (`2037/2623`, `121/521`, `7/43`, `7/61`, `679/2623`, the monotonicity claims for `u` and `R`) is justified in the text as displayed; add the missing one-line justification where a specialist would ask "why" (the audit's step map identifies where). No change to the structure of the proof.
4. **Section 5's "What is proved and what is open"**: verify every status claim (unconditional for which `q`, what is computed, what is only observation) against the audit table and the opened sources; tighten wording only to make it exactly true. The honesty frame is unchanged: nothing weakened, nothing overstated, no `sorry`-like gap hidden in prose.

Binding constraints for every edit: no mathematical claim is added that the repository and the sources do not support; every new inequality is displayed with its comparison; every citation correction is its own commit; no theorem is renumbered; the draft line ("Not yet reviewed by specialists") stays.

## Constraints and reporting

- **Frozen means frozen**; no Lean edits; no existing tag moved. The diff against `gt-brief-08`'s HEAD touches only `specs/gt-brief-09.md`, `docs/gt_paper_audit.md`, `docs/INDEX.md`, and the paper `.md`. Show `git diff --name-only <start> HEAD` at the end; any other path is a defect.
- **Honest accounting**: a workstream-correspondence table (workstream, commits, deliverable), counts of rows in each audit table by Match class, the full list of mismatches/UNVERIFIED/UNTRACED items, and which sketch-labelled results were completed and which were not (with the missing step named). No netting of failures against successes.
- **Stop-and-report conditions** (do not patch around them): a paper statement that is false or not what Lean proves; a cited statement that differs materially from its source; a displayed polynomial or numeric value that does not check; a numeric claim with no traceable computation; a sketch whose completion would require a result not in the repository or the sources. Each is listed with location and evidence, and the paper is left as it is at that point unless the correction is mechanical and the evidence unambiguous (then it is its own commit, labelled).
- Commits: the spec; the audit document in stages; the citation audit; then one commit per expanded result. Standard `Generated with [Devin]` trailer. Tag **`gt-brief-09` created locally at the last commit, not pushed**; master pushed through the penultimate commit per convention; the `gt-brief-07` and `gt-brief-08` tags are not pushed by this brief.
- Final message: Step-0 positions, the workstream table, the audit-table summaries, the stop-and-report list, the `git diff --name-only` output, and which paper results now meet the acceptance standard.

## Sequence beyond this brief (informational; not part of the work)

Planned after review of this brief, in this order: **gt-brief-10**, the equality classifications of [5] at `q > 3` in Lean (Proposition E at `q > 3`, Theorem A part (2) equality half, the equality cases of Corollary B), a gt-brief-05-shaped proof brief on already-extracted inputs; **gt-brief-11**, an extraction brief for the equality classification of [4] (its Proposition 7), in the gt-brief-06 pattern, since `docs/gt_dependencies.md` extracted only the inequality half. The solvability stratum of [2] stays out of scope unless a consumer appears.
