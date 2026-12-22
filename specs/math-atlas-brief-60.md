# Math Atlas: Brief 60

The K-frame interface — fully typed, literature-faithful, and audited against the Chen assembly

This is an **interface-and-scope brief, not an implementation brief.** Brief 59 decided the frame: the type-II machinery is the Koukoulopoulos ch. 26 template, the consumption shape is the well-factorable-weighted remainder of the modern Chen literature, and the useful object is not arbitrary sequence variance but **a structured weighted remainder whose factorisation can be preserved through the proof** — a much more specific formalisation target. This brief settles that target's interface before any substantial proof is committed to. The milestone, verbatim: **produce a fully typed, literature-faithful K-frame interface, and demonstrate that the existing Chen assembly can consume it without hidden strengthening or weakened hypotheses.** Nothing in this brief is a theorem; nothing distributional advances; the honesty frame is unchanged.

## Step 0. Push the preceding state

Verify `git status` clean. `git push origin master` (never force) — master carries the Brief-59 commits through `e10cf11` plus review-side commits through `c82d29e`; if rejected, stop and report. Then push the `brief-59` tag (at `e10cf115e71cfcbe68994e3df7d82f71b8c7da87`) and verify both with `git ls-remote`. For this brief's own tag `brief-60`: create it locally at the end, **do not push** until the reviewer asks.

## T0. Housekeeping (own commit)

Commit `specs/math-atlas-brief-60.md` unchanged.

## Workstream 1. Freeze the K-frame input contract (own commits)

Write the exact Lean-level propositions for the K-frame inputs in a new compile-only interface file (suggested home: `lean/PsiQ2/SophieGermain/LowerBound/`, naming consistent with the existing obligation files). The contract covers, at minimum:

- **The weight classes as Lean definitions.** Well-factorability exactly as the literature fixes it (MS §6 / Shao–Teräväinen Def. 1.5 shape: `λ` 1-bounded on `[1,R]` such that for *every* `ST = R` a decomposition `λ = γ ∗ δ` exists with 1-bounded factors supported on `[1,S]`, `[1,T]`), Dirichlet convolution in the project's established style, support conditions as explicit hypotheses. Prime-convolved well-factorable as a separate class per MS Hypothesis 6.3(1).
- **The large-conductor / type-II input proposition** — the weighted-remainder shape: for every weight in the class, of the stated level, the signed weighted remainder sum with the stated savings. Every quantifier written out: moduli ranges, squarefree/coprime conditions, uniformity parameters, what the remainder `r(A,d)` is at the type level.
- **The small-conductor input proposition** — the restriction-aware equidistribution shape of Theorem 26.4's input: coprimality restrictions inside, log-power moduli, uniformity in the restriction parameter. Written as the interface the eventual type-I/Siegel–Walfisz derivation must supply — a named obligation, never an assumption in use.
- **Every design decision documented in the file header**: binder structure, coprimality placement, level and savings parameterisation, what was fixed verbatim from which source line. These registrations freeze — exactness is the deliverable.

Discipline: compile-only `Prop`s and definitions, fingerprinted per the established discipline (`FINGERPRINT_brief60.txt` for exactly the new entries), axiom-audited, wired into `check.sh`. **No frozen obligation is modified** — `bilinearDistribution_obligation` stays untouched as the faithful Harper registration; the register records the relationship plainly. No analytic black box is implemented; no proof obligation is discharged in this brief.

## Workstream 2. The dependency map (own commit)

For every input in the WS1 contract, classify exactly one of:

1. **Discharged** — an existing project theorem covers it (the character sieve is the known example; verify at the exact-shape level, not narratively).
2. **Elementary formalisation** — finite algebra or classical analysis with no analytic input: named as a costed task, not assumed trivial.
3. **Genuine analytic obligation** — named, with the exact literature source that would supply it and the ineffectivity/depth classification.

The map is a table with one row per contract component; no component unclassified.

## Workstream 3. Audit the Chen assembly against the interface (own commits)

Trace every coefficient and remainder weight from the MS/Iwaniec formulation into the proposed Lean types, with exact citations at each step:

- The linear-sieve error-term weights (MS Lemma A.1 transmission chain): each `λ±_l` as it appears in the sieve inequalities, mapped to the well-factorable membership it must satisfy.
- The MS Hypothesis 6.3 consumption shape: exactly which moduli, which determinant-twist coprimality, which level, which savings — and whether the WS1 contract's quantifiers match term by term.
- The four instantiation chains of the Brief-49 transformation spec, re-examined against the typed interface: does the typed input suffice for each chain, exactly?

**Hard rule: no informal claim that a weight is well-factorable may substitute for a proved membership or decomposition.** The audit output is the list of exactly which membership/decomposition proofs the consumption chain requires as typed obligations — the proofs themselves are future work, but the requirements must be exact. Any place where the assembly needs more than the interface provides, or less, is a finding stated plainly — hidden strengthening and weakened hypotheses are exactly what this audit exists to exclude.

## Workstream 4. The costing, separated (own commit)

**Entry condition: WS1 typed, WS3 traced — nothing is costed before the consumption is exact.** Cost separately, in lines and friction, with the evidence-calibration discipline of earlier briefs:

1. **The 26.6 core** — the bilinear character-sum estimate. Include a bounded investigation of the Perron question specifically: the mathlib state of truncated contour integrals, or elementary substitutes for the max-over-`y` handling, since this is analytic machinery unlike anything the project has formalized and is the dominant uncertainty in the estimate.
2. **The 26.4 small-conductor input** — as a formalisation target downstream of the genuine analytic obligations, honestly marked as such.
3. **The final Chen assembly** — the bridge from typed inputs to the four L2 hypotheses, per the Brief-49 spec re-costed against the typed interface.
4. **The first theorem provable without new analytic assumptions** — named exactly, with its full input inventory. This is the next proof brief's target candidate.

## Workstream 5. Freeze (own commits)

1. Notebook Brief-60 section: an interface contract, not a proof; nothing distributional is proved; the honesty frame in full.
2. Route pointer; README one accurate sentence; INDEX and obligation register updated — the register records the new typed obligations and their relationship to the unchanged Harper registrations.
3. Full `check.sh`; report `CHECK_EXIT`.
4. Local tag `brief-60`. Do not push.

## Constraints

- **No frozen obligation modified; no analytic black box implemented; no proof obligation discharged.** The Lean content of this brief is exactly the compile-only interface: definitions and `Prop` registrations.
- The Vaughan identity work stays separate and independent; it must not become a dependency of the K-frame unless the literature-derived proof actually requires it — and whether it does is a question the dependency map answers explicitly.
- Every literature claim cites exact pages and theorem numbers, sources opened and read.
- Small green commits. Nothing pushed except Step 0.

## Out of scope

- All proofs — the proof briefs this one scopes.
- Vaughan's identity (independent brief).
- Siegel–Walfisz itself; the sharp large sieve constant.

## Report

Per workstream: the complete typed contract with every design decision; the dependency table in full; the assembly audit with the exact list of required membership/decomposition obligations and any mismatch findings stated first; the separated costing with the first-theorem candidate; the Perron investigation outcome; stalls, access problems, deviations; freeze results.

## Rules (unchanged)

- Do not post anything anywhere. No public claims, no "novel"/"new"/"discovery" wording in committed text.
- Scratch files live only inside the repository at gitignored paths (`tmp/`).
