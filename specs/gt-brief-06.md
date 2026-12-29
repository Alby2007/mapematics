# GT Track: Brief 06

Extraction of the exact-upper-bound paper (the `7/11` theorem) — documentation only, nothing is proved

This is an **extraction brief in the gt-brief-01 pattern: nothing is proved, no Lean file is touched**. The target is Herzog–Longobardi–Maj, *An exact upper bound for sums of element orders in non-cyclic finite groups*, J. Pure Appl. Algebra 222 (7) (2018), 1628–1642, **arXiv:1610.03669v1** (22 pages — the arXiv pagination, per the track's citation convention). This is the paper cited inside [4] as reference [12] — the source of "Theorem 1 of [4]", the `7/11` bound consumed exactly once in [4]'s Proposition 6 at the `q = 2` exclusion step. Formalizing it is what the unscoped `Thm9Statement` ([4]'s inequality for *all* finite groups, not just odd order) is waiting on; the mission consumed nothing of it, which is precisely why it was deferred — but with the mission closed and Tier 1 complete, completeness is now the point.

The reviewer has already opened the PDF and inventoried the contents, so this spec is sharper than gt-brief-01's was. The paper contains **two distinct strata**, and the extraction treats them differently:

- **The upper-bound core**: Theorem 1 (`ψ(G) ≤ (7/11)ψ(C_n)` for non-cyclic `G`, best possible), Proposition 2 (attainment: `ψ(C_{2k} × C₂) = (7/11)ψ(C_n)` for `n = 4k`, `k` odd), Theorem 3 (`ψ(G) < (1/(q−1))ψ(C_n)` strict, `q` the smallest prime divisor), Corollary 4 (odd order: `ψ(G) < (1/2)ψ(C_n)`). **Critical structural fact, verified by the reviewer**: the paper proves Theorem 3 *first* and Theorem 1's proof **consumes Theorem 3** — there is no formalizing the `7/11` theorem without its prerequisite; any future proof brief inherits this order.
- **The solvability stratum**: Theorem 6, Corollaries 7–9, Theorem 10 (which consumes a Ramanujan infinite Euler product `∏(qᵢ²+1)/(qᵢ²−1) = 5/2` — analytic number theory, machine-checked nowhere), Theorem 11. This stratum is extracted at statement-and-dependency level only and is **out of formalization scope** — the extraction documents it so the completeness record is honest, not because anyone will prove it.

## Step 0. Foundation verification and the gt-brief-05 tag push (own commit if anything must change)

1. `git status` clean. Master is expected to be one commit ahead of `origin/master`: the reviewer's gt-brief-05 paper-update commit (`80c31bf`, documentation only). **Push master as the first action**, then verify `git ls-remote origin` agrees.
2. **Push the gt-brief-05 tag**: `git push origin gt-brief-05`; confirm it points at `c1e2948`.
3. `cd lean && bash PsiQ2/check.sh` — report `CHECK_EXIT`. If anything drifted, stop and report.

## T0. Housekeeping (own commit)

Commit `specs/gt-brief-06.md` unchanged.

## Workstream 1. The extraction document shell (own commit)

Create `docs/gt_711_extraction.md` — a new living extraction document of the group-theory track, registered in `docs/INDEX.md` in the same pass. Header discipline exactly as `docs/gt_dependencies.md`: dated, first-of-its-kind declaration, the bibliographic data block (arXiv id, version, page count, the reference-key disambiguation — this paper is [12]-in-[4], and its own internal reference keys differ again: its [1] is the AAI paper, its [10] and [11] are new entries the extraction must identify verbatim), the honesty frame (nothing here is a new result; it is a faithful extraction). Download the PDF to `tmp/` — never committed, per the data discipline.

## Workstream 2. Extract the preliminary section with the consumption lens (own commits)

Section 2 of the paper, **but with the consumption lens, not uniformly** — the extraction must determine, for each preliminary result, exactly which upper-bound-core proofs consume it, because that decides what gets line-by-line treatment. The inventory the reviewer established (verify, don't trust):

- **Machine-checked already** — mark and do not re-extract beyond a citation: Proposition 2.10 (AAI Corollary B including equality-iff-central — the project's `psi_le_mul_complement_and_eq_iff_centralizer`), Lemma 2.2's exact identity and trivial-or-fixed-point-free dichotomy (the project's T2/(7)), Lemma 2.9 (the `ψ(C_n) ≥ 2/(p+1)·n²` bound — verify carefully whether the project's existing T1 machinery covers the `q = 2` case it never exercised, since every application so far was odd-order; this is exactly the kind of accounting error the gt-brief-01 review caught — check the code, not memory), the prime-power `ψ` formula.
- **Lemma 2.1** (`ϕ(n) ≥ (q−1)n/p`) — elementary Euler-totient arithmetic, new to the project; extract its proof.
- **Propositions 2.3–2.6** — the structural spine: Herstein's theorem (abelian maximal subgroup ⟹ solvable, cited as Proposition 2.3 — **an external literature input, almost certainly not in mathlib**), the cyclic-maximal-subgroup solvability (2.4), the small-index dichotomy (2.5), the 2-group arithmetic (2.6) — which cites *Theorem 5.3.4 of [10]*, a classification of 2-groups with a cyclic maximal subgroup, a second external input. **The critical extraction question**: exactly which of these does the proof of Theorem 3, Proposition 2, or Theorem 1 consume, and at which steps? If any of them is consumed only by the solvability stratum, say so explicitly — that moves the external input out of the core's cost.
- Proposition 2.7 (Ramanujan) and Lemma 2.8 — mark immediately as Theorem-10-only, hence out of scope; verify this marking against the proofs of the core.

## Workstream 3. Extract the upper-bound core line by line (own commits)

The heart of the brief. In the paper's own proof order:

1. **Theorem 3** — line by line in project notation. The reviewer notes the visible skeleton (verify, don't trust): averaging with the `ϕ(n)` bound gives `x` with `[G : ⟨x⟩] < p`; the cyclic Sylow argument normalizes; AAI Corollary B descends; the strictness is what makes the result strict. Record exactly where the strict inequality is earned — strictness accounting is the project's most consistently expensive pattern, and the extraction must display it.
2. **Proposition 2** — the attainment computation `ψ(C_{2k} × C₂) = 7ψ(C_k)`, `ψ(C_n) = 11ψ(C_k)` at `n = 4k` — certificate-grade once extracted; note carefully this is **attainment only**: the paper does *not* classify all extremal groups (the intro's "see also [11]" is a cross-reference, not a classification). The extraction must say this plainly so no future brief over-claims an equality classification that does not exist in the source.
3. **Theorem 1** — line by line: the induction on the largest prime divisor `p`, the `ψ(C_n) ≥ 2/(p+1)·n²` averaging, the case analysis, exactly where Theorem 3 enters, and exactly where evenness/2-structure is load-bearing — **the project has never formalized anything about even-order groups**: no oddness hypotheses exist to reuse, the smallest prime divisor is 2 throughout the hard cases, and every piece of the HLM machinery consumption must be checked for hidden oddness assumptions. This parity audit is a required deliverable of the extraction, step by step.

## Workstream 4. The solvability stratum at statement level (one commit)

Theorems 6, 10, 11 and Corollaries 7–9 verbatim with page positions, each with its external inputs named (Herstein, Theorem 5.3.4 of [10], the Ramanujan product, whatever the extraction finds) and an explicit **out-of-formalization-scope** marking. No line-by-line extraction — but enough dependency detail that a future decision to touch any of it is informed. One paragraph, honest: why this stratum is orphaned for the project (external inputs, analytic number theory, zero consumption).

## Workstream 5. The consumption map, reuse inventory, costing, and gap list (own commit)

**Entry condition: WS2–WS4 complete.** Mirror `docs/gt_dependencies.md` §4:

1. **The consumption driver, typed**: the unscoped `Thm9Statement` already exists verbatim in `General/Statements.lean` — display it. Show precisely: with Theorem 1 machine-checked, the `q = 2` step of [4]'s Proposition 6 becomes the comparison `f(2) = 7/11` against the machine-checked 7/11 bound, and the full unscoped statement is a small assembly on top of `thm9StatementOdd_proved`. Type this as a target statement in project notation (no Lean registration — paper-level scoping), including the honest assessment of what that assembly costs *after* the 7/11 theorem exists.
2. **The reuse inventory** — step-by-step machine-checked-status mapping for the core, verified against the codebase. The parity audit of WS3.3 feeds here directly.
3. **The decomposition into proof briefs** — priced in lines with friction named. The calibration basis: the gt-brief-02/03/05 actuals (1403, 2594, 1622 lines respectively). Expected shape: the certificate/elementary layer (Lemma 2.1, attainment), the structural spine (whatever of 2.3–2.6 the core consumes), Theorem 3, Theorem 1, the unscoped-Thm9 assembly — but the extraction decides, not this expectation.
4. **The elementary-attack check** — standing policy, one bounded step per glued piece.
5. **The gap list, precise** — named lemmas, not areas; and the external-input verdicts, explicit: whether Herstein or the 2-group classification touch the core at all, and if they do, whether they are conditionalized as named `Prop` hypotheses in the project's established conditional/unconditional pattern or extracted further.
6. **The honest scope recommendation** — what subset is worth a proof brief, at what cost, with what payoff. The reviewer's prior, to be tested not echoed: Theorem 1 + Theorem 3 + Proposition 2 + the unscoped-Thm9 assembly is the natural complete unit; anything less leaves the 7/11 theorem unproved.

## Constraints

- **Nothing is proved. No `.lean` file is created or modified.** `check.sh` need not run green at intermediate commits for Lean reasons, but no commit may break it — the extraction is docs-only, so it stays green throughout. Documentation commits only; `docs/INDEX.md` updated in the same pass as the shell.
- **The accounting lessons of the gt-brief-01 review are binding precedent**: every machine-checked-status claim verified against the codebase before writing (the `85/301`-style inconsistency, the wrong-file attributions, and the omitted-intermediate-lemma defects were all review-blocking in round one of that brief — the extraction is worthless if its inventory is wrong); every external input named exactly, never gestured at; the parity audit honest about what oddness assumptions hide in reused machinery.
- Page citations to the arXiv-v1 pagination; critical statements and proofs verified against the rendered pages, not only extracted text.
- The extraction does not decide the mission — it prices options. Where judgment is needed, present the evidence and the recommendation separately.
- Report format: workstream correspondence, the external-input verdicts summary, the gap list, and the costed decomposition — this report is what the reviewer scores the extraction against.
