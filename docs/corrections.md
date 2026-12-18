# Corrections register

Post-publication corrections to frozen documents. Frozen files are never edited;
corrections live here.

## 2026-12-17 — findings-14 header date

`docs/findings-14.md` header reads "Date: 2026-04-26". The correct date is
**2026-12-17** (the day Brief 14 was executed and pushed, commit `58f45da`).
Error type: stale template date. Caught by the independent reviewer
(`review/independent_scoring/brief-14-scoring-results.md`). No other content
of findings-14 is affected.

## 2026-12-17 — Brief 14 uncommitted files note

The reviewer observed `.gitignore` and `data/alignment/v3/assembly_report.json`
modified-but-uncommitted at review time. `.gitignore` was committed in the
packaging commit `58f45da` (adds gitignore entries for the HF-carried invariant
tables — intentional). `assembly_report.json` is a regenerated artifact whose
diff is incidental output, committed in the same packaging pass. Working tree
verified clean at Brief 15 start.

## 2026-12-18 — withdrawal of the Brief 15 spec-loss erratum

`docs/decisions.md` (Brief 15 outcomes) records: "specs/math-atlas-brief-15.md was
never committed; unrecoverable (git history, dangling objects, pre-rewrite bundle all
checked). Protocol reconstructed from conjecture/FREEZE15_2.md." **This erratum is
withdrawn.** Briefs are kept in the claude.ai project; the reviewer copied
`specs/math-atlas-brief-15.md` into the repo. The spec is not and was never lost —
the search simply looked in the wrong places (git objects rather than the project
where briefs originate). The Brief 15 protocol as executed is the spec's protocol;
the reconstruction note in decisions.md is superseded. The lesson stands in corrected
form: commit specs at freeze time *into the repo*.

## 2026-12-18 — post-freeze spec-file correction (Brief 16)

The freeze commit `ee0b324` (tag `brief-16-freeze-families`) froze the family list
and decision rules correctly, but the generated `specs_all.txt` committed with it
contained 490 product specs whose base ids were synthetic iso/stress identifiers
(e.g. `lib,10,805|cycl,243`), not SmallGroups-library ids — such members can never
be constructed. These leaked in through a base-extraction implementation bug.
The frozen mathematical rules did not change; the generated spec file was corrected
post-freeze (16,697 -> 16,207 specs over 1,044 -> 1,029 valid bases) and the fix
was committed in `6de6921` with a note. Recorded here per the ground rules: an
implementation bug fix in generated data, not a rule change. No evaluation used
the invalid specs (they would have failed construction anyway).

## 2026-12-18 — lattice coverage scope note (Brief 16)

The stress design computes subgroup lattices only for members of order <= 2048
(pass structure documented in findings-16); large-member `nsub`/`nnorm` fields are
-1 (missing) and treated as missing in evaluation, never as zero. In addition the
2-heavy orders {512, ..., 2048} complete slowly; the nsub evidence window per row
is the tested-member count recorded in `stress_v1.json` and quoted on the expert
sheet. This is a coverage limitation, not a data error.
