# Math Atlas: Brief 58

The extraction of Harper 7.2 part 2 and Proposition 7.4 — the deep half of the coprime sieve track

This is a **literature and audit brief: no proof of any step is attempted.** Briefs 56–57 established the discipline that produced the cleanest proof brief in the project's history: read the classical proof completely, map the consumption chain onto existing machinery, cost honestly — then formalize. The same discipline now applies to the genuinely deep half: Harper's Theorem 7.2 part 2 (the equidistribution-conditional improvement of Theorem 22, where sieve content actually lives) and Proposition 7.4 (the type-II bilinear estimate, whose frozen shape is `bilinearDistribution_obligation`). Both proofs are omitted or merely sketched in Harper; part 2's mechanism propagates small-moduli equidistribution into the improved variance bound and is the first prospective consumption site of the Brief-51/52 character machinery. Nothing in this brief is a theorem; nothing distributional advances; the honesty frame is unchanged.

## Step 0. Push the preceding state

Verify `git status` clean. `git push origin master` (never force) — master carries the Brief-57 commits through `4f6e275` plus the review-side paper commit `a01d2b7`; if rejected, stop and report. Then push the `brief-57` tag (at `4f6e275b3bd3d2c2ab3b247e21337164ec2c2f01`) and verify both with `git ls-remote`. For this brief's own tag `brief-58`: create it locally at the end, **do not push** until the reviewer asks.

## T0. Housekeeping (own commit)

Commit `specs/math-atlas-brief-58.md` unchanged.

## Workstream 1. The part-2 mechanism, located and extracted (own commits)

1. **Re-read Harper's part-2 statement and its exact consumption** with the positional-extraction discipline of Brief 56: the precise equidistribution hypothesis shape (which moduli, which deviation, which max), the precise conclusion bracket `Q(Q + N·log³Q/R)`, and how Proposition 7.4's proof consumes it. Record verbatim with page positions.
2. **Locate the classical proof of the propagation mechanism.** Candidates in order: Montgomery–Vaughan Vol. 2 (local in `tmp/` — its chapter-20 BV proof was previously noted as primes-specific; check whether the general-sequence machinery beneath it is extractable), Montgomery–Vaughan Vol. 1, Bombieri's 1965 original, Davenport's later chapters, Koukoulopoulos ch. 26. Record for each exactly what it contains at the relevant mechanism. **The question is specific**: how does equidistribution at small moduli propagate into the improved variance bound at all moduli — the splitting, the sieve input at each range, the exact source of the `log³Q/R` factor.
3. **Extract the proof line by line** into `docs/sg_character_large_sieve.md` §14, in project notation, every step named with exact citations. Completeness standard of Brief 56: every summation index, weight, range and constant as the literature has them; intermediate estimates recorded exactly as they stand even where they do not match the project interface. Two reading-guide questions, explicit: **(i)** where exactly does the character large sieve (or any sieve input) enter — the project has Theorems 20–22 and wants to know which of them, if any, is consumed; **(ii)** what exactly is the shape of the small-moduli equidistribution input — because that shape is the future Siegel–Walfisz interface, and the project needs it pinned precisely, not approximately.

## Workstream 2. Proposition 7.4 extracted, and the frozen obligation verified against the proof (own commits)

1. **Extract Harper's 7.4 proof** — the sketch given is for the weaker bound; determine whether the weaker bound suffices for the downstream BV assembly or the strong bound is needed, with evidence. The strong bound "requires looking inside the proof of Theorem 7.2" per Harper — with the part-2 extraction of WS1 in hand, determine what that actually costs.
2. **Verify `bilinearDistribution_obligation` against the extracted proof** — not just the statement: does the frozen obligation match what the proof delivers, in strength, shape, and consumability? The documented `log³` vs `log^{3/2}` weakening was verified at statement level in Brief 53; now confirm at proof level. If the frozen obligation is ill-formed for consumption, say so plainly — that is a finding, not a failure.
3. **Map the consumption chain** onto project theorems: which steps consume Theorem 22 (part 1), which the character large sieve, which the conductor reorganization or variance identity — and which consume nothing because they are finite algebra.

## Workstream 3. The arrangement plan and honest costing (own commit)

**Entry condition: WS1 and WS2 have produced complete extractions as defined above.** Decide with documented evidence:

1. **The decomposition into proof briefs** — is part 2 one brief, part 2 + 7.4 one brief, or more? Price each piece in lines and friction, mapped onto the machinery that already exists. State plainly which project machinery is consumed and which is orphaned *for this phase*.
2. **The elementary-attack check** — the Brief-56 process lesson, now standing policy: before accepting that machinery is needed, spend one bounded step asking whether any piece of the arrangement is elementary. After the part-1 surprise, nothing is assumed deep by name.
3. **The gap list, precise**: exactly what glue is missing — named lemmas, not areas.

## Workstream 4. Freeze (own commits)

1. Notebook Brief-58 section: an extraction, not a proof; nothing distributional is proved; the honesty frame in full.
2. Route pointer; README one accurate sentence; INDEX and obligation register updated.
3. If any obligation statements need adjustment or registration as a result of the fidelity findings: compile-only `Prop`s, `FINGERPRINT_brief58.txt` for exactly those, axiom-audited, wired in. Otherwise none, with the verification recorded.
4. Full `check.sh`; report `CHECK_EXIT`.
5. Local tag `brief-58`. Do not push.

## The two honest outcomes

This brief finishes in exactly one of two states, both acceptable:

- **Successful extraction**: complete line-by-line proofs of the part-2 mechanism and 7.4 in §14, the frozen obligation verified or falsified for consumption, and a credible costed decomposition into proof briefs.
- **Unresolved extraction**: a precise account of what remains unclear — which step, in which source — with no pretend arrangement and no fake costing. The classical proof of part 2 may genuinely not exist in the accessible literature in general-sequence form; if so, that fact is the deliverable, stated plainly with the evidence, and the re-scoping question comes back to the reviewer.

## Constraints

- **No proof of any arrangement step** — the hard gate. Understanding-by-proving is recorded as a finding, never undertaken.
- Every step cites exact pages and theorem numbers; nothing from memory or secondary summary.
- No edit to any fingerprint-pinned declaration.
- Small green commits. Nothing pushed except Step 0.

## Out of scope

- All formalization — the proof briefs this one scopes.
- Vaughan's identity, the BV assembly, the well-factorable gluing, Siegel–Walfisz.
- The sharp large sieve constant; sharper variance forms.

## Report

Per workstream: what each source contained with exact references; the extraction completeness declaration; the answers to the two reading-guide questions verbatim; the frozen-obligation fidelity verdict; which outcome the brief closed in, stated first; the decomposition and costing with the orphan accounting; stalls, access problems, deviations; freeze results.

## Rules (unchanged)

- Do not post anything anywhere. No public claims, no "novel"/"new"/"discovery" wording in committed text.
- Scratch files live only inside the repository at gitignored paths (`tmp/`).
