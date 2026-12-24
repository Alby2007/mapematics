# Math Atlas: Brief 92

Source verification and release candidate: the citation for the 2p + 1 endpoint, the paper baseline, and a frozen release-candidate record

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

## Why this brief

Brief 91's audit found that no opened source stated "infinitely many primes p with Ω(2p + 1) ≤ 2" as a separate theorem (source note S8). Since then, a secondary source reproducing the general theorem has been found. The reviewer has opened it:

> S. R. Garcia, F. Luca, K. Shi and G. Udell, *Primitive root bias for twin primes II: Schinzel-type theorems for totient quotients and the sum-of-divisors function*, J. Number Theory 208 (2020), 400–417. Theorem 6 is on pp. 408–409, attributed there to Friedlander–Iwaniec, *Opera de Cribro* \[3, Theorem 25.11\].

As the reviewer reads it, Theorem 6 assumes:
- integers a, c ≥ 1 and b ≠ 0;
- a, b and c pairwise coprime;
- 2 ∣ abc;
- t sufficiently large in terms of abc.

It concludes that #{p ≤ t : ap + b = cs}, where s has at most two prime factors, each larger than t^{3/11}, is at least a positive constant times t/(log t)². The specialisation (a, b, c) = (2, 1, 1) is the project's endpoint, with a quantitative lower bound and a size condition on the prime factors in addition.

This brief has four parts:
- verify that reading independently;
- record it, correcting S8;
- commit paper v48 as the new baseline;
- write a frozen release-candidate record.

There is no new mathematics. **The paper's wording is changed by the reviewer after scoring, as usual. Do not edit the paper.**

**The honesty frame.**
- Theorem 25.11 makes the endpoint a known theorem, with a citable statement. The project's contribution remains the formalisation.
- The Lean endpoint states infinitude only. It does not formalise the external quantitative lower bound, nor the condition that the prime factors exceed t^{3/11}. The records must not suggest otherwise.
- The primary source, *Opera de Cribro* itself, has not been opened by anyone on the project. The records must say that the statement is taken from the 2020 reproduction.

## Read first

- `AGENTS.md`.
- `docs/fidelity_audit.md` §3.1 (the endpoint), and source note S8 in `docs/corrections.md`.
- The Brief 91 scoring, `review/independent_scoring/brief-91-scoring-results.md`, "The endpoint's literature status".
- The paper v48, committed in T0: the Theorem 38 remark and the Theorem 41 closing paragraph.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop before building and report; delete nothing. Verify `git status`. **Push the `brief-91` tag** (at `31fbbf9`), and verify `master` and the tags `brief-65` to `brief-91` with `git ls-remote`. Create `brief-92` locally at the end and do not push it. Push `master` at the end.

## T0. Reviewer files (one commit, unchanged)

Commit these unchanged:
- `specs/math-atlas-brief-92.md`;
- `review/independent_scoring/brief-91-scoring-results.md`;
- the paper at v48: `paper/Sophie Germain primes and the arithmetic input.md` and its regenerated `.docx`, both already modified in the working tree.

**This changes the printed statements of Theorems 15, 18 and 22.** So `docs/FIDELITY_STATEMENTS.md` will be stale after T0, and `gen_fidelity.py --check` will fail. That is expected; WS2 fixes it.

## WS0. Verify the source (own commit, records only)

1. **Open the 2020 paper.** It is on the first author's site (stephangarcia.sites.pomona.edu, PAPERS/PRBTP2.pdf) and in the journal. Read Theorem 6, pp. 408–409, **from the page image, not only the text extraction**: an earlier extraction lost a relation symbol in the hypotheses. Record:
   - **each hypothesis exactly:** a, c ≥ 1 or > 1; b ≠ 0 or b ≥ 1; pairwise coprimality; 2 ∣ abc; "sufficiently large in terms of abc";
   - **the conclusion:** the counted set, the lower bound with its constants W(abc), B and 31 (or whatever is printed), and the t^{3/11} condition;
   - **the attribution** to \[3, Theorem 25.11\];
   - **how the paper applies Theorem 6 in its §3:** with which (a, b, c), so as to confirm that a = 1 is allowed.
2. **The specialisation (2, 1, 1).** Check every hypothesis: pairwise coprime, 2 ∣ abc, a = 2 ≥ 1, c = 1 ≥ 1 (this needs "≥ 1", not "> 1"), b = 1 ≠ 0. Write the conclusion for 2p + 1.
3. **The Lean endpoint against that conclusion.** Show that "at least c·t/(log t)² primes p ≤ t with 2p + 1 = s, Ω(s) ≤ 2, for all large t" implies `∀ P₀, ∃ p > P₀, p.Prime ∧ IsAlmostPrime 2 (2p + 1)`. Include s ≠ 0. Settle from the page, or from the source's notation section, whether "at most two prime factors" counts with multiplicity (P₂, so Ω(s) ≤ 2) or counts distinct primes (ω(s) ≤ 2). **This matters.** With distinct primes, s = p₁²p₂ would be allowed: each factor exceeds t^{3/11}, and 3·(3/11) < 1, so the size condition does not exclude it. That s has Ω(s) = 3, and the implication to the Lean endpoint would fail. **The reviewer's reading is that the 2020 paper does not settle this.** Its Theorem 6 says only "at most two prime factors", and its §3 never uses squarefreeness. If you find no explicit statement either way, do not stop. Record the relation as "source implies paper, provided 'at most two prime factors' means P₂ with multiplicity, the standard sense for Chen-type theorems; to be confirmed in the primary \[3\]", and carry that proviso into every record. If the source explicitly counts distinct primes, treat it as WS0 item 4. State plainly that the converse fails: Lean proves infinitude, not the count, and not the t^{3/11} condition.
4. **If the page shows c > 1, or anything else that excludes (2, 1, 1),** stop. Record exactly what it shows, and report. S8 then stands as it is.
5. **Primary source.** If *Opera de Cribro* is available to you, read Theorem 25.11 at the page and record it. If not, say so; that is the expected outcome.

## WS1. Records (own commit)

1. **`docs/fidelity_audit.md` §3.1:** add the WS0 findings. Change the endpoint's relation from "related only" to "source implies paper", citing \[3, Theorem 25.11\] as reproduced in the 2020 paper's Theorem 6. Keep the earlier text, marked as superseded by Brief 92.
2. **`docs/corrections.md`:** append a dated amendment to S8. It records that a reproduction of the general theorem was found, that its specialisation covers the endpoint, and that the primary has not been opened (unless WS0 item 5 opened it). Do not delete or rewrite the original S8.
3. **The README "Current status", STATUS §1, and the ENDPOINTS generator prose:** replace "known as a consequence of Chen's method" with wording that cites the theorem, for example: "a known theorem: the case (a, b, c) = (2, 1, 1) of Friedlander–Iwaniec's linear-form Chen theorem \[*Opera de Cribro*, Theorem 25.11\], as reproduced by Garcia–Luca–Shi–Udell (2020, Theorem 6); the formalisation proves the infinitude only". Regenerate `docs/ENDPOINTS.md`.
4. **Do not touch the paper.** In the report, list the paper sentences the reviewer should change: the Theorem 38 remark, the Theorem 41 closing paragraph, and the reference list, which needs the 2020 paper.

## WS2. The fidelity catalogue after T0 (own commit)

Re-run `tools/gen_fidelity.py` to regenerate `docs/FIDELITY_STATEMENTS.md` against paper v48. Update `docs/fidelity_map.tsv` if v48 changed an item's paragraph count; Theorem 22's "in fact" clause moved out of the statement. Then confirm that the WS2 verdicts of Brief 91 for Theorems 15, 18 and 22 are now **exact**, and change them in `docs/fidelity_audit.md` with a dated note. F1 and F2 were §10 omissions, so v48 also changes their verdicts to exact: check that the newly listed declarations exist (the fidelity check does this), and update.

## WS3. The release-candidate record (own commit)

Write `docs/RELEASE_CANDIDATE.md`, a factual one-page record for Alby. Assert nothing that the gate does not check. It records:
- **the commit and tag** (brief-92) and the pinned Lean and mathlib versions;
- **the endpoint,** verbatim from `#check`, with its `#print axioms` output, produced fresh by a scratch file in the gitignored `tmp/`;
- **the gate:** `check.sh` exit status, fingerprint count, baseline headline count, and broken links;
- **the paper version** (v48) and the reviewer's pending v49 changes (WS1 item 4);
- **the limitations, in plain words:**
  - the result is known (with the citation);
  - its constants are ineffective (Siegel);
  - the Lean endpoint states infinitude only;
  - the Sophie Germain conjecture remains open;
  - the open obligations listed in STATUS §3.1 are off the critical path;
- **reproduction steps from a fresh clone:** the commands, and the expected build time on this machine.

**Nothing in this file is posted anywhere.** Alby decides what is released and where.

## WS4. Freeze

- No Lean changes are expected. If none, add no fingerprint file beyond what the records check requires, and say what it required.
- `CHECK_EXIT:0`, including the fidelity check.
- **Commit every records edit before the freeze.**
- The local tag `brief-92`, not pushed. Push `master` and confirm with `ls-remote`.

## Stop rules

- WS0 item 4.
- **Never cite a page you did not read.** Quotations from the 2020 paper stay under 15 words; otherwise paraphrase with the page.
- **Never describe the Lean endpoint as proving the quantitative bound,** or the size condition on the prime factors.
- **Never edit the paper,** frozen documents or fingerprint-pinned statements.

## Constraints

- No Lean beyond the scratch file in `tmp/`.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Keep LF line endings. Never read `.env`.
- Nothing is called new, novel or a discovery. **No posting:** no PRs, Zulip posts, emails or releases. Do not bump mathlib.

## Report

- WS0: each hypothesis and the conclusion of Theorem 6 as read from the page; whether (2, 1, 1) is admissible; the endpoint implication; whether the primary was opened.
- WS1: the records changed, and the list of paper sentences for the reviewer.
- WS2: the regenerated catalogue, and the updated verdicts.
- WS3: the release-candidate record, summarised.
- Freeze results, commit hashes, and the local tag.
