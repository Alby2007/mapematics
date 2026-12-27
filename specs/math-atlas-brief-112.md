# Math Atlas: Brief 112

Repair H. Record in the library that the encoded `wellFactorableLevel_obligation` is false, add the corrected hypothesis (C1), re-derive the 3/11 count from it, prove the corrected hypothesis at level ½ as a non-vacuity witness, and audit every other open hypothesis for the same kind of defect.

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

## Why this brief

Brief 111 found that `wellFactorableLevel_obligation θ` is false for every θ: it quantifies over all ε > 0 and then asks for μ with 0 < μ < θ − ε, which does not exist once ε ≥ θ. The reviewer confirmed this in Lean. So `chenCount311_lower_of` and every theorem with that premise are vacuous as stated, and paper v58's Theorem 42 rests on nothing.

**The decision (proposed by the reviewer, approved by Alby before hand-off):** adopt candidate correction **C1** (notes §66.1 item 4), the bound 0 < ε < θ, as a **new** declaration alongside the frozen one. C2a and C2b (the strength defect) are **not** adopted in this brief: with C1 the hypothesis is true or false on its merits, implied by an Elliott–Halberstam-type statement for {2p + 1}, and stronger than the opened fixed-class theorems (notes §66.1). That is the honest conditional, and the records must say so.

**This brief also guards against the same failure elsewhere.** A false premise passes the build, the axiom audit, the numerics and the records check. Every open hypothesis gets a satisfiability check.

**Hard requirements:**
- **Additions only.** `WellFactorableHyp.lean`, `ChenMainTermsWF.lean`, `ChenCount311.lean` and every other frozen file stay byte-identical. The old declarations stay, recorded as defective.
- **No mathematics beyond the repair.** The new chain must be the old proofs with the one added argument, reusing every lemma that does not mention the hypothesis. Do not re-prove the Iwaniec machinery.
- H, corrected, stays **open** at 29/50. Nothing claims it is proved there.

## Read first

- `AGENTS.md`; notes §66 (especially §66.1 item 4, C1 and its consumption at `ChenMainTermsWF.lean:193–195`); `docs/corrections.md` (the two Brief 111 entries).
- `WellFactorableHyp.lean`, `ChenMainTermsWF.lean`, `ChenAssemblyL.lean`, `ChenCount311.lean`, `SanityChen311.lean`: every declaration whose statement or proof mentions `wellFactorableLevel_obligation`. List them first (`grep -rn wellFactorableLevel_obligation lean/`).
- For WS2: `ChenDistribution.lean` (Brief 71: `chenRemainder_sum_le_of_siegelWalfisz`, `typeII_of_siegelWalfisz`) and `siegelWalfisz_obligation` (status proved).
- `docs/OBLIGATIONS_baseline.txt`: every `HYP` with `status=open`, and every premise listed on a `HEADLINE` line.

Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, in Git Bash.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop before building and report; delete nothing. Verify `git status`. **Push the `brief-111` tag** (at `3b57709`), and verify `master` and the tags `brief-65` to `brief-111` with `git ls-remote`. Create `brief-112` locally at the end and do not push it. Push `master` at the end.

## T0. Reviewer files (one commit, unchanged)

Commit these unchanged:
- `specs/math-atlas-brief-112.md`;
- `review/independent_scoring/brief-111-scoring-results.md`.

The paper is **not** changed this round. The reviewer makes v59 after this brief.

## WS0. The defect, in the library (own commit)

New file `lean/PsiQ2/SophieGermain/LowerBound/WellFactorableHypBounded.lean`:
1. `theorem wellFactorableLevel_obligation_false (θ : ℝ) : ¬ wellFactorableLevel_obligation θ`. The proof is a few lines (take ε = θ when θ > 0, ε = 1 otherwise). Its docstring says what the defect is and points to `docs/corrections.md`.
2. `def wellFactorableLevelBounded_obligation (θ : ℝ) : Prop`: **exactly** the old body with `ε < θ →` added after `0 < ε →`. Nothing else changes: the same coefficient class, lengths, sifting range, coprimality, remainder, total and error. The docstring states the C1 provenance, that the bound matches Iwaniec's 0 < ε < 1/3 in spirit, and that it is open at θ = 29/50.
3. Register it in the baseline as `kind=obligation`, `status=open`. Register the old one as `status=refuted` if the tooling supports a new status value; otherwise keep `status=open` and record `refuted by wellFactorableLevel_obligation_false` in the audit file of WS3. Report which.

## WS1. The chain, from the corrected hypothesis (own commit)

New declarations, alongside the old ones, ending in
`chenCount311_lower_of_bounded (hH : wellFactorableLevelBounded_obligation (29 / 50)) : ∃ X₀, …`
with **exactly** the conclusion of `chenCount311_lower_of`, and its Ω form `chenCount311_lower_of_bounded_omega`.
- Rebuild only the declarations whose statement or proof takes the hypothesis. The expected change is the one call `hH εH hεH0` becoming `hH εH hεH0 hεHθ`, with `hεHθ : (1 : ℝ) / 2000 < 29 / 50` by `norm_num`. Everything else is reused by name.
- Put the new declarations in one or two new files. **Do not edit** the old files.
- Report the line count. Expected: small, a few hundred lines at most. If it is far larger, stop and report why before writing it.
- `#print axioms` for both new headlines: only `propext`, `Classical.choice`, `Quot.sound`. Add them to `AxiomAudit`.

## WS2. Non-vacuity: the corrected hypothesis at level ½ (own commit)

Prove `wellFactorableLevelBounded_obligation (1 / 2)` with no premise, from the library's proved Siegel–Walfisz and the Brief 71 reductions. By triangle inequality: each squarefree d = mn arises from at most τ(d) coprime pairs, so the bilinear remainder is bounded by a τ-weighted sum of |msRemainder x d| over d < MN, and MN ≤ 4x^{1/2−ε} for large x.
- **Target:** θ = 1/2. **If** the library's absolute-remainder bound does not cover moduli up to 4x^{1/2−ε}, or gives only a fixed power of log instead of every A, prove the strongest version the library supports (for example every θ < 1/2, or with a fixed A) and state exactly what is missing. Do not write new analytic theory to close the gap.
- Name it `wellFactorableLevelBounded_half` (or `_of_lt_half` for the fallback). Register it as concluding the obligation at that parameter (a `HYP_CONCLUDED_BY` line if the tooling supports parameterised conclusions; otherwise record it in WS3's audit file).
- The point: the corrected hypothesis is **true** at ½, so it is satisfiable, and 29/50 asks for an extension above ½. Records must say exactly that, and no more.

## WS3. The satisfiability audit of every open hypothesis (own commit)

New `docs/hypothesis_audit.md`. One row for each `HYP` with `status=open` in the baseline, and for each declaration that appears as a premise on any `HEADLINE` line:
- the quantifier prefix, written out;
- a **refutation attempt**: does any choice of the universally quantified variables make an existential impossible, a range empty, or a bound unsatisfiable (as with ε ≥ θ)? Try each one in scratch Lean under `tmp/`;
- a **witness**, if cheap: a proved instance at a weaker parameter, or a citation of an existing library theorem that proves a special case;
- the verdict: "satisfiable, witness …", "no refutation found by inspection; no witness", or "**refuted**".

**Stop rule.** If any other hypothesis is refuted, record it in the audit and in `docs/corrections.md` as a finding, add a scratch proof under `tmp/`, and **stop that line of work**. Do not repair it in this brief. The reviewer and Alby decide.

**Tooling (small).** Extend `check_records` so that every `status=open` `HYP` in the baseline must have a row in `docs/hypothesis_audit.md`. The check fails if a row is missing.

## WS4. Records and freeze

- **`docs/corrections.md`:** an entry stating that C1 was adopted, with the new declaration names; that the old declarations stay as frozen records of the defect; and that Theorem 42 now rests on `wellFactorableLevelBounded_obligation (29/50)`.
- **Notes §67:** the repair, the WS2 witness (exactly what level it reaches), the audit summary, and one paragraph on what the corrected hypothesis is. It is true at level ½ (WS2). It would follow from an Elliott–Halberstam-type bound for {2p + 1}; that is our analysis, so label it. It is stronger than the opened single-split fixed-class theorems (§66.1). And it is open at 29/50.
- **`README`, `STATUS`, `RELEASE_CANDIDATE.md`, the endpoint map and the fidelity map:** the conditional headline is now `chenCount311_lower_of_bounded`. Keep the old names listed as superseded and vacuous. The fidelity map row for Theorem 42 points to the new declarations, and Hypothesis (WF_θ) to `wellFactorableLevelBounded_obligation`. The fidelity check will report the paper's wording as a mismatch until v59; report that and do not edit the paper.
- A new fingerprint file for the new declarations, wired into `check.sh`; the old fingerprints unchanged. The baseline is regenerated with additions only (plus the status change of WS0 item 3, if the tooling supports it).
- `CHECK_EXIT:0`.
- Commit every records edit before the freeze. The local tag `brief-112`, not pushed. Push `master` and confirm with `ls-remote`.
- **Do not edit the paper.**

## Stop rules

- **No change** to any existing `.lean` file except `AxiomAudit.lean` (appended) and the `check.sh` wiring.
- **Never claim** that the corrected hypothesis holds at 29/50, that the class obstruction is resolved, or that the 3/11 count is unconditional.
- If WS1 needs more than the one added argument, stop and report.
- If WS3 refutes another hypothesis, record it and stop that line.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`. No apostrophe-suffixed names.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Keep LF line endings. Write nothing outside the repository except scratch files under the gitignored `tmp/`. Never read `.env`. Never commit any copy of a paper.
- No posting, no emails to authors. Do not bump mathlib, and never build mathlib from source.

## Report

- WS0: the refutation theorem, the new definition (printed), and how the old one is registered.
- WS1: the new headlines (`#check` printed), the line count, the axioms.
- WS2: exactly what was proved at or near level ½, and any gap.
- WS3: the audit table, every verdict, and any refutation.
- Freeze results, commit hashes, and the local tag.
