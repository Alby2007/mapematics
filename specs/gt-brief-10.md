# GT Track: Brief 10

The extraction of Proposition 7 of [4] and of the equality classifications of [5] at `q > 3`: what they consume, what they cost, whether they can be proved

This is an **extraction brief in the gt-brief-01/06 pattern: nothing is proved, no `.lean` file is touched**. It is the prerequisite for any Lean brief on the equality classifications of [5] at `q > 3`, for the following reason, which the earlier plan of this track got wrong and which this brief exists to settle:

**The equality classifications of [5] at `q > 3` are not self-contained.** In `docs/gt_dependencies.md` §3.4.4 (Proposition E at `q > 3`), step Eq.1 — the direct-product branch `G = M × C` — closes only by invoking **Theorem 9's own equality classification**, which is **Proposition 7 of [4]**, and §2.5 of the same document records that Proposition 7 in turn rests on two unformalised external inputs: the Shen–Chen–Wu prime-power classification (Theorem 4.4(1) and Lemma 4.2 of [4]'s reference [16]) and Lemma 2.1(7) of the `2m` paper (maximality of `C_F(P)`). gt-brief-05 excluded every `q > 3` equality classification for exactly this reason. So the order of work is: first Proposition 7 of [4] (this brief extracts it), then the equality classifications of [5] (Proposition E at `q > 3`, Theorem A part (2)'s equality half, the equality cases of Corollary B at `q > 3`) which consume it. A proof brief on [5]'s equality half cannot precede an answer to whether Proposition 7 can be formalised at all.

Read `AGENTS.md` first, in particular: *Frozen means frozen*, *Honesty framing is part of the mathematics*, *Literature claims require opened sources*, *Git discipline*, and *Documentation conventions*. The gt-brief-01 and gt-brief-06 review lessons are binding precedent: every machine-checked-status claim verified against the codebase before writing; every external input named exactly, never gestured at; no source quoted from memory.

## What this brief decides (the questions the extraction must answer)

1. Exactly what does Proposition 7 of [4] say, and exactly which cases of it does Proposition E at `q > 3` need? Eq.1 applies it to a group `M` of **odd** order whose smallest prime is `r ≥ p > q ≥ 5`; the extraction must say whether the odd-`q` case of Proposition 7 suffices (it should be checked, not assumed) and what that scoping removes (for instance the `q = 2` case with `Q₈`).
2. Which of the two external inputs does the **odd-`q`** proof consume, at which steps, and can each be obtained: (a) opened and extracted, (b) replaced by an elementary argument, or (c) neither, in which case the equality half at `q > 3` is not formalisable without importing a cited result and must be priced and recommended against, or conditionalised as a named `Prop` hypothesis in the project's established pattern.
3. What does the equality half of [5] need beyond Proposition 7, and how much of it is already machine-checked (Proposition D at `q > 3` was machine-checked in gt-brief-05; the `q = 3` equality in gt-brief-03)?
4. A costed, honest decomposition into proof briefs — or the recommendation not to proceed.

## What is in and out of scope

- **IN**:
  - **[4], Proposition 7 and Theorem 5's equality part** (arXiv:1901.09662, Section III, pp. 7–11 per the existing extraction): the statement, the definition of "`q*`-group" as used there, and the proof, line by line in project notation, for the case the consumption requires, with the remaining cases at statement-and-dependency level.
  - **The two external inputs**: Shen–Chen–Wu's prime-power result and Lemma 2.1(7) of the `2m` paper — statements, where they are used, and whether sources can be opened.
  - **[5], Proposition E at `q > 3`, Theorem A part (2) (equality half), and the equality cases of Corollary B at `q > 3`**: re-extracted from the opened source, with the dependency on Proposition 7 shown at the exact step.
- **OUT, explicitly**:
  - Every `.lean` file, fingerprint, baseline, `check.sh`.
  - The paper (`paper/`): untouched.
  - Corollary C of [5] (the `n = mq^α` table): it needs further papers and has no consumer.
  - The solvability stratum of [2], Theorem 5 of [4] beyond what Proposition 7 requires, and anything that is not an equality classification.
  - Any proof of anything. If the extraction finds an elementary argument, it is **recorded** (with its steps), not formalised and not asserted in the paper.
  - Frozen documents; existing tags.

## T0. Housekeeping (three own commits, in this order)

1. **Commit `specs/gt-brief-10.md` unchanged.**

2. **The gt-brief-09 audit note (review item 1).** The gt-brief-09 review found a gap in the *paper's* proof of Theorem 11(1) that the audit did not record. The proof handled only the alternative "a Sophie Germain prime lies in `(q, 2q−3]`"; for the alternatives "`2q+1` prime" and "`4q+1` prime" it never showed that every index-`j ≥ 2` configuration of the second family is strictly below a first-family candidate. The reviewer closed it in the paper in commit `bb2aba2`, by adding the two comparisons `B(q) − J(q+2) > 0` and `qConfigValue(q, 4q+1) − J(q+2) > 0`. The Lean development is not affected (`SGConditionStrict` and `configMax_eq_two_candidates` carry the whole hypothesis disjunction). In `docs/gt_paper_audit.md`:
   - Add a dated, additive review-correction note recording the above, and amend the **Theorem 11(1) row** (the row currently marked `exact` with "the polynomial inequality of the proof sketch is inside `JOne` — WS3 display target") so that it records that the *paper's prose* had a missing case and that it is closed in `bb2aba2`; the `exact` Lean-correspondence judgement stands, since it concerns the Lean statement.
   - **Verify before writing**: read the diff of `bb2aba2` and the current Theorem 11(1) paragraph of the paper; re-derive the two single-fraction numerators with exact computer algebra (state the check and its output in the note), confirm they match the paper, and confirm the Lean statement covers all three alternatives by reading the declaration's hypotheses. Do not copy the numerators from this spec.
   - Do not edit the paper or any other file; `docs/gt_paper_audit.md` only.

3. **Push (review item 2) — explicitly authorised by the user for this brief.** The user has authorised pushing the following, and nothing else:
   - `git push origin master` — this publishes commit `bb2aba2` (the reviewer's gt-brief-09 paper commit) and the T0 commits above. Before pushing, show `git log --oneline origin/master..HEAD`.
   - The three local tags: `gt-brief-07` (expect `f559635`), `gt-brief-08` (expect `8a37a2d`), `gt-brief-09` (expect `a376871`). **Verify each target against these hashes before pushing and stop and report on any mismatch.** Push them individually (`git push origin gt-brief-07`, etc.); **never** `--tags`, never a force push, never move or re-create a tag. The `gt-brief-09` tag deliberately sits at `a376871`, before the reviewer's `bb2aba2`; that is correct and stays.
   - After pushing, `git ls-remote origin master` and the three tags must agree with local; report the output. Do not push the `gt-brief-10` tag (created at the end, local only).

## Workstream 1. The extraction document shell (own commit)

Create `docs/gt_prop7_extraction.md`, a living extraction document of the group-theory track, registered in `docs/INDEX.md` in the same pass, header discipline exactly as `docs/gt_dependencies.md` and `docs/gt_711_extraction.md`: dated, bibliographic data block (arXiv id and version of [4] and [5], page counts, reference-key disambiguation — [4]'s own reference [16] (Shen–Chen–Wu) and [14] (the `2m` paper) are different keys from the same works in the project paper's bibliography and in [5]; say which is which), the honesty frame (nothing here is a new result; it is a faithful extraction). Download PDFs to `tmp/`, never commit them.

## Workstream 2. Proposition 7 of [4], line by line (own commits)

1. The statement, verbatim with page position, and the definition of a `q*`-group as [4] uses it. State precisely how it relates to Theorem 9's classification in [5] ("`n = q²k`, `(k, q!) = 1`, `G = C_q × C_q × C_k`") and which of the two is the form Eq.1 consumes.
2. **The construction direction** (`G = (C_q × C_q) × C_k` attains `f(q)`): present the computation, and check it against the project's existing numerals (`psi_klein`-style prime-power-squared products; the existing parametric extremal formulas) — which of it is already machine-checked.
3. **The uniqueness direction, for odd `q` first**, in the paper's order: the prime-power case; the case `p > q` with Cases A and B; each step with its inequality verified against the rendered page (not only extracted text), each citation resolved to an opened source or marked UNVERIFIED. For each step: the project declaration that carries it (grepped, not recalled) or "no corresponding declaration".
4. **The `q = 2` and even cases at statement level**, with what the machine-checked 7/11 theorem (gt-brief-07: `hlm711_theorem1`) now makes of the step the paper discharges by the 7/11 comparison. State clearly whether the odd case alone suffices for the consumption of Eq.1.
5. **Parity and scoping audit**: every use of oddness or of `q` being odd in the proof, so a future formalisation can be scoped honestly.

## Workstream 3. The two external inputs (own commits)

For each of **Shen–Chen–Wu** (the maximum of `ψ` among non-cyclic groups of order `q^r`, attained by `C_q × C_{q^{r−1}}` and `M_{q^r}`, value `(q^{2r} + q³ − q² + 1)/(q + 1)`, Theorem 4.4(1) and Lemma 4.2 in the source's numbering) and **Lemma 2.1(7) of the `2m` paper** (`C_F(P)` is maximal in `F` when `ψ(G)` is second-largest; identify the exact hypotheses):

1. **Source accessibility.** Try to open each source (arXiv, journal, institutional repositories). Record what was opened, what was not, and where it was looked for. The `2m` paper (Comm. Algebra 47 (2019)) was already found not to be on arXiv in the gt-brief-09 citation audit; do not repeat the search blindly, but do say if any new access route exists. An input whose source cannot be opened is **UNVERIFIED**, with the exact statement as cited inside [4] and [5] recorded and attributed to *that* citation, never to the unopened source.
2. **What exactly the odd-`q` proof consumes of it**, at which step, in which strength (e.g. does Case B need all of Lemma 2.1(7), or only the weaker fact that `[F : C_F(P)]` is prime in the situation at hand?).
3. **The elementary-attack check — standing policy, a bounded step per input.** Is there an elementary route to the specific consequence the proof needs, using what the repository already has (the cyclic-subgroup-of-prime-index machinery, `ψ`-ratio multiplicativity, the coprime-action lemmas, the `p`-group element-order bounds)? For the Shen–Chen–Wu input the consequence is only that no non-cyclic `q`-group of order `q^r`, `r ≥ 3`, has `ψ` at or above `f(q)ψ(C_{q^r})`; test whether a direct argument from the element-order count works before treating the classification as required. Present any argument found as a sketch with its steps; do not claim it correct without displaying the comparison.
4. A verdict for each input, one of: **obtainable and extractable**; **replaceable by an elementary argument (sketched)**; **external and unobtainable — conditionalise as a named `Prop` hypothesis, or drop the target**. State the cost implication of each.

## Workstream 4. The consumption side: [5]'s equality half at `q > 3` (own commits)

From the opened [5] (arXiv:1905.12291), pp. 4–5 and 12–13, verify against the rendered pages:

1. Proposition E(2) and Theorem A part (2)'s equality half: statements verbatim; the proof steps Eq.0–Eq.4 as in `docs/gt_dependencies.md` §3.4.4, **re-checked line by line** (the earlier extraction was at consumption-driven depth for this half); the exact point where Proposition 7 enters (Eq.1) and the exact form in which it is needed.
2. The equality cases of Corollary B at `q > 3`: the gt-brief-05 reviewer found that Corollary B's part-(2) equality case consumes Proposition E at `q > 3` directly. Verify against the source and say what, if anything, of Corollary B's equality statement is not already covered.
3. Inventory, against the codebase (grepped): what of Eq.0–Eq.4 is machine-checked (the gt-brief-05 Proposition D at `q > 3` machinery: `hlm_propD_qgt3` and the variable-`q` glue; the gt-brief-03 `q = 3` equality; `psi_le_mul_complement_and_eq_iff_centralizer`, `hlm_lemma25` with its equality propagation, the `g_q`/`f` monotonicity certificates), what is a variable-`q` generalisation of existing `q = 3` equality code, and what is new.
4. Whether the equality half at `q > 3` is formalisable **without** Proposition 7 in any weakened form that still has content (the `G ≠ M × C` branches are independent of it; is any honest partial statement possible without burning the names the full statement needs? gt-brief-05's reviewer treated that as forbidden; re-examine and say so either way, with reasons).

## Workstream 5. The consumption map, costing, and recommendation (own commit)

**Entry condition: WS2–WS4 complete.**

1. The consumption driver, typed: the target statements in project notation (no Lean registration — paper-level scoping), including the exact form of the extremal group (`C_q × C_p × C_p × C_{m₁}` and the exactness conditions on `n`) and how it is expressed with the project's existing encodings (`hlmF`, `Nat.nextPrime`, `psiRatio`).
2. The reuse inventory, step by step, verified against the codebase; the gap list as **named lemmas, not areas**.
3. The decomposition into proof briefs, priced in lines with friction named. Calibration: gt-brief-02/03/05/07 actuals (1403, 2594, 1622 and 3175 lines; gt-brief-07 overran its pricing by roughly 38% at the overall level, and WS4/WS5 there by about 2×, so price certificate-heavy and structural-glue-heavy work with that in mind rather than at the optimistic end). The expected shape — Proposition 7 at the needed scope; then Proposition E at `q > 3`, Theorem A(2)'s equality half, Corollary B's equality — is a prior to be tested, not a conclusion.
4. **The honest scope recommendation, evidence and recommendation presented separately**: whether to proceed, in what order, at what cost, for what payoff. The payoff statement must be exact: none of this is consumed by Corollary 2 or by any result of the project paper; it would complete the formalised content of [4] and [5], and it would change the formal-verification section of the paper only by removing the sentence that the `q > 3` and [4] equality classifications are not formalised. "Do not proceed" and "proceed with a conditionalised input" are legitimate recommendations and are to be argued on the evidence, not avoided.
5. The external-input verdicts summary and the exact list of what would have to be conditionalised if the recommendation is to proceed without an obtainable source.

## Constraints and reporting

- **Nothing is proved. No `.lean` file is created or modified.** The diff against the starting commit touches only `specs/gt-brief-10.md`, `docs/gt_paper_audit.md`, `docs/gt_prop7_extraction.md`, `docs/INDEX.md`. Show `git diff --name-only <start> HEAD` at the end; any other path is a defect. No Lean build is run.
- Page citations to the arXiv-v1 pagination; critical statements and proofs verified against rendered pages, not only extracted text. For any source that cannot be opened, **UNVERIFIED**, with the statement attributed to the citing paper; never quote from memory; never weaken or strengthen a statement to make a step close.
- The extraction does not decide the track's course — it prices options. Where judgment is needed, present the evidence and the recommendation separately.
- **Stop-and-report conditions**: Proposition 7 as stated in [4] is not what Eq.1 of [5] consumes; a step of either proof does not close as printed (the gt-brief-06 "strict-plus-strict" lesson: reconstruct and test every comparison, do not trust the printed justification); a machine-checked-status claim that the codebase does not bear out; an external input whose statement as cited differs between [4], [5] and the source.
- Commits: spec; audit note; push (no commit); shell; one commit per extracted piece; WS5. Standard `Generated with [Devin]` trailer. Tag **`gt-brief-10` created locally at the last commit, not pushed**; master pushed through the penultimate commit per convention.
- Final message: the T0 outputs (the CAS check for the audit note; `git log --oneline origin/master..HEAD` before the push; the `ls-remote` verification after); the workstream correspondence table; the answers to the four questions above, each with the evidence; the external-input verdicts; the named gap list; the costed decomposition; the recommendation; the `git diff --name-only` output.
