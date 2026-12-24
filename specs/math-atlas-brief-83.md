# Math Atlas: Brief 83

Tidy-up after the linear sieve, and a scouting survey for Siegel–Walfisz

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

## Why this brief

Brief 82 proved `linearSieve_obligation`. Chen's argument for 2p + 1 is now machine-checked conditional on `siegelWalfisz_obligation` alone. Before that programme starts, this brief:
1. brings every record into one consistent state;
2. classifies the obligations that remain open;
3. makes the endpoint map checkable;
4. consolidates the source notes;
5. surveys what a proof of Siegel–Walfisz would need, against what mathlib and the project already have.

This is mostly records work. Little or no new Lean is expected.

**The honesty frame:**
- No mathematical claim changes, and no obligation changes status, except under the narrow rule in WS2.
- Nothing is called new.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop before building and report; delete nothing. Verify `git status`. **Push the `brief-82` tag** (at `9f66fb9`), and verify `master` and the tags `brief-65` to `brief-82` with `git ls-remote`. Create `brief-83` locally at the end and do not push it. Push `master` at the end.

## T0. Reviewer files (one commit, unchanged)

Commit these unchanged:
- `specs/math-atlas-brief-83.md`;
- `review/independent_scoring/brief-82-scoring-results.md`;
- the paper `.md` and `.docx` (version 46). This includes v45's Theorem 40 and the reviewer's removal of the last six nested sub/sup constructions, in §§4, 5, 8 and Theorem 33.

## WS1. Records consistency (own commits)

Read through these and make them mutually consistent with the state at Brief 82:
- `README.md`;
- `docs/STATUS.md`;
- `docs/INDEX.md`;
- `lean/PsiQ2/ARCHITECTURE.md`;
- the notebook, and the route notes;
- `docs/chen_positivity_plan.md`;
- `docs/linear_sieve_plan.md`.

In particular:
1. **The latest-frozen-brief line, the honest status sentence and the paper map** (through Theorem 40) agree everywhere they appear.
2. **Superseded statements are marked as superseded,** not deleted: anything that still says Chen's argument rests on the linear sieve, on the switched distribution, or on three hypotheses. Keep frozen history intact. Where a document is frozen, note the supersession in the live index instead.
3. **A small consistency check.** `tools/check_records.py`, wired into `check.sh`, verifies at least:
   - that the README's latest-frozen-brief line names the highest `FINGERPRINT_briefN.txt` present;
   - that every obligation status quoted in `docs/STATUS.md`'s registry matches `OBLIGATIONS_baseline.txt`.

   It must pass on a fresh clone. Check against tracked files, as `check_doc_links.py` does since Brief 69.

## WS2. The open obligations, classified (own commit)

These are the registered entries still `status=open`:
- `siegelWalfisz_obligation`;
- `chenL3MissingSpan`;
- `typeIICharacterSum_obligation`;
- `largeSieve_obligation`;
- `gaussSumNormPrimitive_obligation`;
- `bilinearDistribution_obligation`;
- `RestrictionAwareSmallConductorInput`;
- `Thm9Statement`;
- `SGDyadic`.

For each, add to the `docs/STATUS.md` registry a classification with evidence: where it is defined, which headlines use it (from the baseline), and the records that explain it. Use these categories:
- **(a) Open, on the critical path.** Expected: `siegelWalfisz_obligation` only.
- **(b) Superseded by a later route.** For example, `chenL3MissingSpan`, superseded by the dyadic chain of Brief 75; and possibly `RestrictionAwareSmallConductorInput` and `bilinearDistribution_obligation`.
- **(c) Misregistered or believed false; do not prove.** For example, `typeIICharacterSum_obligation`, the misread bracket of Brief 60, which the reviewer's numerical test indicates is false.
- **(d) A different track, or out of scope.** For example, `SGDyadic` (Hypothesis (D) about Sophie Germain primes, believed true but open in mathematics); `largeSieve_obligation` (the sharp constant); `Thm9Statement`.

The categories are the reviewer's guesses; correct them with evidence.

**The one exception to "no status changes":** if an open obligation can be proved in under about 150 lines directly from the library or mathlib (`gaussSumNormPrimitive_obligation` may be one, since mathlib proves |τ(χ)|² = q for primitive χ), prove it and change its status to proved, as its own commit with its own audit entry. Otherwise classify only. Never edit a registered statement.

## WS3. The endpoint map (own commit)

Write `tools/gen_endpoints.py`, generating `docs/ENDPOINTS.md` from `OBLIGATIONS_baseline.txt`. For a curated list of headline endpoints (the Chen chain: Theorems 33–40, the Bombieri–Vinogradov chain: Theorems 28–32, the Brun survivor bound: Theorem 15, the upper bounds: Corollary 12 and Theorem 11), list:
- the declaration;
- its paper theorem number;
- its premises exactly as the baseline records them;
- whether it is current or superseded, and by what.

Wire into `check.sh` a check that regenerating gives the committed file. The current Chen endpoint must show premises [siegelWalfisz_obligation]; the superseded ones (Briefs 74, 75, 76) keep their recorded premises, marked superseded.

## WS4. Source notes (own commit)

Consolidate `docs/corrections.md` so that every source note has one entry, in one consistent format: source, location, the issue, its effect on the project, and the brief that found it. At least these must be present:
- the GSM 203 p. 202 misprint (Brief 74);
- the Kumchev–Tolev (4.11) point about λ⁻ (Briefs 77–78);
- the [BJS] Lemma 9 and Lemma 12 constants (Brief 78);
- the omission of Φ(w) ≥ 0 in Lemma 7 of arXiv 2007.08774 (Briefs 81–82);
- the Brief 60 bracket.

Do not delete existing errata entries; merge duplicates with a cross-reference.

## WS5. Scouting survey for Siegel–Walfisz (own commit; no Lean)

Write `docs/siegel_walfisz_survey.md`. Every claim about a source needs an opened source with pages; every claim about mathlib needs a file and declaration name, checked in the project's pinned mathlib.

1. **The target.** `siegelWalfisz_obligation` verbatim, and its fidelity status (the reviewer's audit compared it with Montgomery–Vaughan Cor. 11.21 and found it implied).
2. **What mathlib already has,** in the pinned version. The reviewer saw these; verify and extend:
   - `Mathlib/NumberTheory/LSeries/Nonvanishing.lean` (`LFunction_ne_zero_of_one_le_re`, `LFunction_apply_one_ne_zero`);
   - `PrimesInAP.lean`;
   - `WeakPNT.lean` (`tendsto_sum_log_prime_modEq_div_atTop`: the qualitative PNT in progressions for fixed q, with no error term);
   - `WienerIkehara.lean`;
   - `ZetaZeros.lean`;
   - `DirichletContinuation.lean` and the Gauss-sum files.

   For each, say what it gives towards SW. Then state clearly what is **missing**: an error term; uniformity in q; a zero-free region for L(s, χ); the treatment of an exceptional real zero; Siegel's theorem.
3. **What the project already has:** Perron's formula (Lemma 23), the character machinery (Briefs 61–63, 76), the Möbius and PNT log-power implications (Theorem 32: SW ⇒ PNT with log-power error), and the explicit analytic infrastructure.
4. **The mathematical route,** from opened sources (Koukoulopoulos GSM 203 chs. 11–12, which the project has used at the page; any open lecture notes; Davenport only if opened). Lay out the standard proof:
   - the zero-free region of de la Vallée Poussin type for L(s, χ), uniform in q, with at most one exceptional real zero;
   - Landau–Page;
   - Siegel's theorem L(1, χ) ≫_ε q^{−ε} (ineffective);
   - the explicit formula or contour argument from the zero-free region to ψ(x; χ), with the exceptional zero handled by Siegel;
   - the passage to π(x; q, a) against li(x)/φ(q) in the registered form.
5. **External formalisations,** for study only: they are not dependencies, and no mathlib bump. Note whether the PrimeNumberTheoremAnd project (or similar) has zero-free regions for ζ or L(s, χ) and Perron-type contour lemmas. Record the licence, and what could be adapted with attribution, as was done for the Selberg sieve code.
6. **A proposed brief sequence,** with deliverables, size estimates and risks. Name the hardest step (likely the uniform zero-free region, or Siegel's theorem) and how it could be split.

## WS6. Audit, records and freeze

**Audit.** If WS2 proved an obligation, record its status change exactly; otherwise the baseline is unchanged. The new checks (WS1, WS3) must pass in `check.sh`.

**Records.**
- `docs/STATUS.md`, `docs/INDEX.md` (with the survey, the endpoint map and the new tools).
- A new `docs/siegel_walfisz_plan.md` stub, pointing to the survey's proposed sequence.
- The README's latest-frozen-brief line.

**Freeze.**
- If any Lean declaration was added: `FINGERPRINT_brief83.txt`, wired into `check.sh`, and the axiom audit extended. If none was added, record that in the notes and skip the fingerprint file.
- `CHECK_EXIT:0`.
- **Commit every records edit before the freeze.**
- The local tag `brief-83`, not pushed. Push `master` and confirm with `ls-remote`.

## Stop rules

- **Never edit a frozen statement or a registered obligation.** Reclassification is records-only.
- **If WS2's small proof exceeds about 150 lines** or needs a new hypothesis, abandon it and classify instead.
- **If a records inconsistency reveals a mathematical problem** (a claim stronger than what is proved), stop and report it before changing anything.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Make small green commits. Keep LF line endings. Write nothing outside the repository. Never read `.env`.
- Literature claims need opened sources.
- Nothing is called new, novel or a discovery. No posting. Do not bump mathlib.

## Report

- WS1: what was inconsistent and how it was resolved; the checks added.
- WS2: the classification table, and whether any obligation was proved.
- WS3: the endpoint map's current Chen row, and the number of endpoints listed.
- WS4: the consolidated source notes.
- WS5: a summary of the survey: what mathlib has, what is missing, the route, and the proposed sequence with sizes.
- Freeze results, commit hashes, and the local tag.
