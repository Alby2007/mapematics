# AGENTS.md — working in this repository

This is a computational mathematics repository: a machine-checked Lean 4 /
mathlib development (`lean/PsiQ2`) of sharp bounds for sums of element orders
in odd-order groups and of an explicit Sophie Germain sieve, plus the legacy
concept-graph pipeline it grew out of. Work is organised in numbered **briefs**
(protocols in `specs/math-atlas-brief-*.md`), each frozen at a git tag when
done. Read `README.md` first; `docs/INDEX.md` classifies the documentation.

## The gt-track fossilization contract (added 2026-12-23, gt-brief-01)

This repository (`maths2`, remote `mapematics-gt`) is the group-theory-paper
track, forked from `mapematics` at master `c6721a0`. The contract:

1. **The sieve track is fossilized here.** The Sophie Germain sieve
   development — everything the upstream track actively develops — is a
   frozen snapshot in this repository and is never edited here; it continues
   upstream. Conversely the group-theory development is fossilized upstream:
   all group-theory work happens in this repository.
2. **Brief namespace.** This track's specs are `specs/gt-brief-*.md` and its
   freeze tags are `gt-brief-NN`, disjoint from the upstream
   `math-atlas-brief-*` series by design. The upstream briefs and tags in the
   shared history keep their original names.
3. **Cross-pollination is manual cherry-pick only.** There is no merge
   workflow between the two repositories; a needed upstream or downstream
   change is ported deliberately, one commit at a time, and recorded as such.
4. **The mission** is the paper *A sharp bound for sums of element orders in
   non-nilpotent groups of odd order*: first closing its last honesty gap —
   the two cited-but-unformalized dependencies of Corollary 2 — then bringing
   the expository proof sketches to specialist standard. The honesty frame is
   unchanged.

Everything below this section is the upstream snapshot; where it says "this
repository" it describes the shared history and the shared disciplines, which
continue to apply unchanged.

## Research pipeline

Work moves through nine stages: conjecture, stress test, literature search
(including GitHub), paper proof, internal review by someone other than the
author, Lean formalisation, refinement, paper, publication. Don't skip a
stage. A project may go back one. Record negative results. Internal review is
not specialist review, so say which checks have not been done. Changes of
mathematical direction and publication need the owner's approval. Project IDs
and the register are kept outside this repository.

## Non-negotiable disciplines

These are enforced by review and by `check.sh`; violating them is the worst
thing an agent can do here.

1. **No proof artifacts, ever.** No `sorry`, `admit`, `axiom`,
   `native_decide`, `implemented_by`, `unsafe`, no `debug.skipKernelTC`
   anywhere outside `PsiQ2/Blueprint.lean` (which must stay unimported).
   `check.sh` scans for exactly these.
2. **Frozen means frozen.** Statements frozen at a brief tag are protected by
   fingerprint checks — never edit a frozen theorem's statement. Frozen
   *documents* (see `docs/INDEX.md`) are never edited either; post-publication
   errata go in `docs/corrections.md`, never in the frozen file. When adding
   to a frozen line of work, add new declarations alongside, exactly as Brief
   47 added `*_exp_two` endpoints next to Brief 45's.
3. **The conditional/unconditional distinction is load-bearing.** Unproved
   analytic inputs are explicitly named `Prop` hypotheses (the `SGDyadic` /
   `ChenWeightedSieveInput` pattern), never silent assumptions, never
   papered over by adjacency in a diagram. Every theorem's docstring states
   plainly which it is.
4. **Honesty framing is part of the mathematics.** Every `piSG` endpoint in
   this project is an upper bound. Brun survivor counts are not `piSG` bounds
   and not bounded almost-primes. Nothing here is evidence toward the Sophie
   Germain conjecture. Do not weaken these statements in docs, comments, or
   commit messages; do not call anything new, novel, or a discovery.
5. **Literature claims require opened sources.** Never cite from memory or
   secondary summary alone; the brief specs require sources to be opened and
   read at the relevant theorem.

## Build and verify

```
cd lean
lake build
bash PsiQ2/check.sh
```

- `check.sh` is the authoritative integrity gate: forbidden-artifact scan,
  full library build, frozen-statement fingerprint comparison for the frozen
  briefs, axiom audit, proof-term closure check. Run it before considering
  any Lean change done. A full build is slow; budget for it.
- `PsiQ2/OBLIGATIONS_baseline.txt` records what every headline theorem
  assumes (`lean/PsiQ2/Audit/ObligationAudit.lean`, run by
  `scripts/obligation_audit.lean`); whenever a brief changes what a headline
  theorem assumes, or adds one, regenerate it deliberately with
  `lake env lean ../scripts/obligation_audit.lean > PsiQ2/OBLIGATIONS_baseline.txt`
  from `lean/` and say why in the commit message, since `check.sh` fails on
  any difference.
- Use `python3` on PATH; on Windows run shell scripts from Git Bash or an
  equivalent POSIX shell.
- Python pipeline tests: `pytest` (markers in `pytest.ini`; `slow` tests
  reproduce pipelines and compile Lean).

## Environment

- Lean toolchain `leanprover/lean4:v4.36.0` via elan; a portable elan may live
  in `.tools/elan-home` (gitignored, machine-local). `check.sh` finds it.
- mathlib is pinned (`lean/lake-manifest.json`); obtain it with
  `cd lean && lake exe cache get`. **Never build mathlib from source.**
- Python 3.14+; exact pins in `requirements.txt`.
- `ANTHROPIC_API_KEY` goes in `.env` (gitignored). Never commit `.env` or any
  secret. Do not read or print `.env` contents.

## Git discipline

- Never move, rename, delete, or force-push a pushed ref; never rewrite
  history. Freeze tags are immutable.
- Commit brief specs into the repo at freeze time (a Brief-15 lesson; see
  `docs/corrections.md`).
- Large regenerable artifacts are not all in git — they are mirrored in the
  private HF dataset `cybercatcatcher/mapematics-data`; see
  `data/MANIFEST.md` before regenerating or committing big outputs. Do not
  commit multi-megabyte run outputs.

## Documentation conventions

- `docs/INDEX.md` classifies every document as living, topic, frozen,
  superseded, or brief working document — check it before editing or citing
  a doc. Update it when adding a document.
- `docs/sophie_germain_notebook.md` is the living reading guide and endpoint
  inventory for the sieve track; `lean/PsiQ2/ARCHITECTURE.md` is the module
  map. Both must be updated in the same brief that changes what they describe.
- The paper drafts in `paper/` track the project; the `.docx` files are
  generated (`node paper/export_docx_sg.js` from the repo root, after
  `npm install` in `paper/`; the first argument selects the paper, defaulting
  to the Sophie Germain paper — for the group-theory paper use
  `node paper/export_docx_sg.js "Sharp bound sums of element orders odd order"`)
  — regenerate, don't hand-edit. The group-theory paper's figures
  (`paper/fig_*.png`) are generated by `python3 paper/make_figures.py` from the
  repo root — deterministic exact-rational output, regenerate, don't hand-edit.
- **Paper updates are part of brief review.** When a brief passes review,
  the reviewer updates the relevant paper's `.md` source with the brief's
  results in the paper's own style — numbered results in sequence, the
  honesty framing unchanged, the formal-verification section's declaration
  list and tag reference current — regenerates the docx, and versions the
  circulation copy. The versioning format is `<title> N.docx` in
  `~/Downloads`, where `N` is the next integer after the highest number
  already present there (the Sophie Germain paper reached 10 before the
  Brief-49 update, which is therefore 11). The repository itself keeps only
  the canonical unnumbered docx in `paper/`; never commit numbered copies.
- **The docx format is part of the deliverable.** The circulated format is
  fixed: Cambria throughout (11pt body), A4 with 1-inch margins, centred
  title block (bold 16pt title, author, italic draft line), centred bold
  "Abstract" label with the abstract justified and indented both sides,
  justified body at 1.15 line spacing, black bold 12pt section headings,
  full-width single-bordered tables, centred page number in the footer.
  `paper/export_docx_sg.js` implements this format directly — do not
  "simplify" it back to library defaults, and after regenerating, verify
  the look against the previous numbered copy before circulating. (The
  first version-11 export lost the format by relying on the docx library's
  built-in defaults; caught by the user, fixed in the script.)

## Cost-conscious verification

- Lean fingerprints and the axiom audit are cheap; the full `lake build` is
  the expensive step. For comment/docs-only changes, a build is still the
  only way to be sure nothing else moved — but docs-only PRs that touch no
  `.lean` file need no Lean verification at all.
