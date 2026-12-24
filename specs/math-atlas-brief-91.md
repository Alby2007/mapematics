# Math Atlas: Brief 91

The statement-fidelity audit: does the formal development prove what the paper says, and what the cited literature states?

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone, re-checks a sample of your verdicts against the sources itself, and scores against private expectations. Do not write review files.

## Why this brief

Brief 90 closed the last hypothesis on the critical path. `exists_prime_almostPrime_two_mul_add_one` has no premises and only the standard axioms. A machine-checked proof only certifies the statement Lean checked, though. It does not certify that the statement is the theorem the paper names, or that the paper's theorem is the one in the literature it cites.

This brief audits those two gaps for every numbered result in the paper. They are:
- the gap between the **Lean statement** and the **paper statement**;
- the gap between the **paper statement** and the **published statement** it claims to formalise, imply or follow.

**The purpose is accuracy, not promotion.** Every finding may only confirm, qualify or downgrade a claim. This brief never adds a claim, strengthens a headline, or calls anything new. The deliverables are:
- a verdict for each result, with evidence;
- a list of every place where the paper or the records say more than is proved, or say it differently;
- small Lean sanity checks showing that the key definitions mean what they are meant to mean.

The reviewer, not the builder, makes any change to the paper.

## Read first

- `AGENTS.md`.
- The paper `paper/Sophie Germain primes and the arithmetic input.md` (v47, committed in T0), in full. It has 47 numbered items: Theorems 1–41, with the Lemmas, Propositions, Corollaries and Hypotheses (S), (M), (SW), (T), (LS) and (SD). The declaration list is in §10.
- `docs/ENDPOINTS.md`, `docs/STATUS.md`, `lean/PsiQ2/OBLIGATIONS_baseline.txt`, and `docs/corrections.md` (including the consolidated source notes S1–S7).
- `review/hypothesis-fidelity-audit.md`, the reviewer's earlier audit of two registered obligations. Read it and do not edit it. This brief extends it to everything.
- The local sources in `tmp/` (gitignored):
  - GSM 203, which is Koukoulopoulos \[13\];
  - Davenport \[16\];
  - Montgomery–Vaughan;
  - the other PDFs already used.
- arXiv sources by their pinned versions: Matomäki–Shao \[12\], Kumchev–Tolev \[14\] and Bordignon–Johnston–Starichkova \[15\].

Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, in Git Bash.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop before building and report; delete nothing. Verify `git status`. **Push the `brief-90` tag** (at `af977f0`), and verify `master` and the tags `brief-65` to `brief-90` with `git ls-remote`. Create `brief-91` locally at the end and do not push it. Push `master` at the end.

## T0. Reviewer files (one commit, unchanged)

Commit these unchanged:
- `specs/math-atlas-brief-91.md`;
- `review/independent_scoring/brief-90-scoring-results.md`;
- the paper at v47: `paper/Sophie Germain primes and the arithmetic input.md` and its regenerated `.docx`, both already modified in the working tree.

## WS1. The statement catalogue, machine-generated (own commit)

1. **`docs/fidelity_map.tsv`,** maintained by hand. It has one row per numbered paper item, with these columns:
   - item, for example "Theorem 41";
   - the Lean declarations that formalise it, as listed in paper §10;
   - the role of each: *statement*, *consequence* or *hypothesis registration*.

   Hypotheses map to their registered `*_obligation` definitions. If an item has no declaration, or §10 lists one that does not exist, record that as a finding; do not invent a mapping.
2. **`tools/gen_fidelity.py`.** It writes a small Lean file into `tmp/` (gitignored), outside the build, with `#check @decl` and `#print decl` for every mapped declaration, and for every definition those statements use that is defined in the project. It runs `lake env lean` on that file, and writes `docs/FIDELITY_STATEMENTS.md`: each item's paper statement, quoted from the paper, next to the verbatim Lean output.
3. **Wire `gen_fidelity.py --check` into `check.sh`.** It must fail if the map names a declaration that does not exist, or if the generated file is out of date. If running Lean inside `check.sh` is too slow, have the check compare against the declarations' fingerprint entries instead; say which you chose.

## WS2. Lean against paper, for every item (own commits)

In a new `docs/fidelity_audit.md`, give each of the 47 items a verdict on Lean against paper. Use exactly one of these:

| Verdict | Meaning |
|---|---|
| **exact** | The same mathematical content, after unfolding definitions. |
| **Lean stronger** | Lean proves more, for example a wider range or an explicit constant. Say how. |
| **Lean weaker** | Lean proves less. Say exactly what is missing: a narrower range, an extra hypothesis, an existential where the paper has an explicit value, or a constant depending on more than the paper says. |
| **different** | Neither implies the other as stated. Explain. |
| **unmapped** | No declaration formalises it. |

For each item, check at least these:
- **Quantifier order:** whether constants are chosen before the variables they must be uniform in.
- **Ranges:** natural versus real x; strict versus non-strict inequalities; thresholds; "for all large x" against an explicit x₀.
- **What each hypothesis of the Lean statement is,** and whether the paper states it.
- **Counting conventions:** Ω versus ω, multiplicity, and whether n = 1 or n = 0 are allowed.
- **Effectivity:** whether the paper's "explicit c" corresponds to a concrete value in Lean, or only to ∃ c.

Priority order, if time runs short:
- **first,** Theorems 35–41 and Hypotheses (SW) and (LS);
- **then** Theorems 20–34;
- **then** Theorems 1–19.

Every item must at least have a verdict before the freeze, even if its notes are short.

## WS3. Paper against the published source (own commits)

For every item that the paper calls "known", "classical", "the form X prints", "a form that his printed statement implies", "the case k = 1 … of Theorem 13.2", "of the type of Corollary 18.13", or attributes to a named author, open the source and record in `docs/fidelity_audit.md`:
- **the published statement,** verbatim or near-verbatim with page, under the 15-word quotation limit where the source is copyrighted; otherwise give a precise paraphrase with the page;
- **the relation:** *paper = source*, *source implies paper* (with the one-line argument), *paper implies source*, *related only* (the same method, a different statement), or *source not found*;
- **any misprint or omission in the source** that the formalisation exposed. Cross-reference S1–S7, and add new source notes to the consolidated section of `docs/corrections.md`.

**These are mandatory, whatever time remains:**
1. **The endpoint (Theorem 41's consequence):** infinitely many primes p with Ω(2p + 1) ≤ 2.
   - Find an opened published statement of this result for the linear form 2p + 1, or of a general linear-form Chen theorem that specialises to it, and record exactly what it says.
   - Chen 1973 \[1\] states the p + 2 and Goldbach cases. If no opened source states the 2p + 1 case, the paper's words "the result is known" rest on the method, not on a stated theorem. **Record that plainly,** with the sources checked; the reviewer will adjust the paper's wording.
   - Check \[9\] (Goldston–Graham–Pintz–Yıldırım), which the paper cites for this, at the page.
2. **Hypothesis (SW) against GSM 203 Theorem 12.1** (p. 118), and against the reviewer's earlier audit. Theorem 41 claims to prove exactly the registered form; check that the registered form is implied by the printed Theorem 12.1. Check also that the paper's description "a form that his printed statement implies" is correct in that direction.
3. **Hypothesis (LS) against GSM 203 p. 202 and Kumchev–Tolev §4.2,** including the λ⁻ point S3, and against Iwaniec's linear sieve as usually stated. Record the ranges of u for F and f.
4. **Theorem 28 (Bombieri–Vinogradov) against GSM 203's statement,** and Theorem 35 against Corollary 18.13.
5. **The analytic chain of Theorem 41 against GSM 203:**
   - Theorem 7.2;
   - Lemma 8.6;
   - Theorem 12.3;
   - Theorems 12.5 and 12.7;
   - Theorem 12.4 (S7);
   - Theorems 12.9 and 12.10.

   For each, say whether the Lean headline implies the printed statement, is implied by it, or differs. In particular, Lean's Theorem 12.3 uses the region with log(q·max(1, |t|)) and q ≥ 3, and Lean's 12.10 is stated for real zeros only. Check both against the book.

## WS4. Definitions, junk values and vacuity (own commits)

1. **The definitions audit.** For every project definition appearing in any headline statement, give its intended meaning and check that the Lean definition has it, including the edge cases. At least:
   - `IsAlmostPrime` (Ω with multiplicity; n = 0 excluded; n = 1 allowed?);
   - `primeCountAP` (the range 0..x inclusive; the residue convention `Nat.ModEq`; q = 0?);
   - `logIntegral` (from 2; its value for x < 2);
   - `thetaAP`, `psiAP`, `psiChi`;
   - the sieve functions;
   - `exData` and its fields;
   - `InZeroRegion`;
   - every other definition WS1 surfaces.
2. **The junk-value sweep.** For every headline, list each use of:
   - division (x/0 = 0);
   - `Real.log` at 0 or negatives;
   - `Real.sqrt` of negatives;
   - `rpow` at base 0 or negative;
   - natural subtraction;
   - `⌊x⌋₊` of negatives;
   - `tsum` of non-summable families (= 0);
   - `LSeries` off its region;
   - `LFunction 1 1`;
   - `deriv` of non-differentiable functions (= 0);
   - `limUnder`.

   For each, state why the junk value cannot make the statement hold vacuously or mean something unintended, for example "guarded by 1 ≤ q", "x₀ ≥ 3", or "only applied on Re s > 1". **Any use that is not guarded is a finding.**
3. **Non-vacuity.** For every headline with hypotheses, and every registered obligation, show that the hypotheses are satisfiable: a Lean `example` that exhibits an instance, or a one-line argument where an instance would be huge. This catches the failure found once before, when a registered obligation turned out to hold trivially (the non-concentration correction, recorded in corrections.md). For each obligation now proved, also say whether its proof uses its content, or whether it is trivially true.
4. **Sanity anchors in Lean.** In a new file `lean/PsiQ2/Sanity.lean`, write small checks by `decide` or `norm_num`, with no `native_decide`, as headlines with no premises. At least:
   - `IsAlmostPrime 2 15`, `IsAlmostPrime 2 25`, ¬`IsAlmostPrime 2 30`, ¬`IsAlmostPrime 2 0`;
   - `primeCountAP 100 4 1 = 11` and `primeCountAP 100 4 3 = 13`;
   - an instance of the endpoint's predicate at a small p (p = 2, 3, 5, 11);
   - and anything else that pins a definition's meaning.

   These are evidence about definitions, not results. Name them `sanity_*`.

## WS5. The records-and-paper claims sweep (own commit; records only)

List every sentence in the README, `docs/STATUS.md`, `docs/ENDPOINTS.md` and the paper that makes a claim about:
- what is proved;
- what is unconditional;
- what is effective or explicit;
- what is known or classical;
- what is new;
- what the result implies about Sophie Germain primes.

For each, record *supported* (cite the WS2–WS4 entry), *overstated* (say exactly how), *understated*, or *unclear*. **Do not edit the paper;** the reviewer will. Correct the README, STATUS and ENDPOINTS where they overstate, and record each correction in `docs/corrections.md`.

## WS6. Audit, records and freeze

**Audit.**
- Add the `sanity_*` headlines (WS4 item 4), all with no premises.
- Regenerate the baseline deliberately. **The only additions are the sanity headlines,** and no existing line changes.
- The records check, the endpoint check and the new fidelity check must pass.

**Records.**
- `docs/fidelity_audit.md` is the main deliverable. It opens with a one-page summary table: item, verdict on Lean against paper, relation of paper to source, and open issues.
- `docs/INDEX.md`, `docs/STATUS.md` (a link to the audit), the README's latest-frozen-brief line, and `ARCHITECTURE.md` if the tools changed.

**Freeze.**
- `FINGERPRINT_brief91.txt`, wired into `check.sh`.
- The axiom audit extended (standard three only), with no apostrophe names.
- `CHECK_EXIT:0`.
- **Commit every records edit before the freeze.**
- The local tag `brief-91`, not pushed. Push `master` and confirm with `ls-remote`.

## Stop rules

- **Never change a frozen or fingerprint-pinned statement to improve a verdict.** A mismatch is a finding, not something to fix here.
- **Never cite a source you did not open, or a page you did not read.** "Source not found" is an acceptable verdict.
- **Never upgrade a claim.** If the evidence would support a stronger claim than the paper makes, note it as *understated* and leave the wording to the reviewer.
- **If a Lean statement is found to be wrong in a way that undermines a headline,** for example vacuous, or relying on a junk value, stop the other workstreams. Write `review/brief-91-finding.md` with the exact statement and the reason, commit, push `master` (no tag), and report.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`.
- Never edit frozen documents; errata go in `docs/corrections.md`.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Make small green commits. Keep LF line endings. Write nothing outside the repository except the scratch Lean file under the gitignored `tmp/`. Never read `.env`.
- Quotations from copyrighted sources stay under 15 words, one per source passage; otherwise paraphrase with the page.
- Nothing is called new, novel or a discovery. No posting. Do not bump mathlib.

## Out of scope

- New mathematics, or proving any remaining obligation.
- Editing the paper (the reviewer does it from WS5's list).
- Effective versions.

## Report

- The summary table, with counts by verdict for Lean against paper, and by relation for paper against source.
- Every item with a verdict other than *exact* / *paper = source* / *source implies paper*, with one line each.
- The endpoint's literature status (WS3 item 1), exactly.
- The junk-value and vacuity findings, including "none".
- The WS5 list of overstated or unclear sentences, and the records corrected.
- The obligation-baseline diff.
- Line count.
- Freeze results, commit hashes, and the local tag.
