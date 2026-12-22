# Math Atlas: Brief 59

The frame decision — which route to the type-II distribution input, decided on evidence

This is an **audit and analysis brief: no proof of any step is formalized, and no Lean file is touched anywhere in it.** Brief 58 closed with the extraction verdict that the classical proof of Harper 7.2 part 2 does not exist in accessible literature in general-sequence form, exactly one step missing — the small-conductor dilation arrangement. The reviewer has directed that the next move is not reconstruction but a frame decision: the project's actual consumption is the type-II first-moment estimate for specific well-factorable sequences, and the literature contains fully proved templates for exactly that object. Four candidate frames are investigated in parallel and compared; the output is a decision with evidence, not a proof. Nothing in this brief is a theorem; nothing distributional advances; the honesty frame is unchanged.

## Step 0. Push the preceding state

Verify `git status` clean. `git push origin master` (never force) — master carries the Brief-58 commits through `df94f08` plus review-side commits through `1749552`; if rejected, stop and report. Then push the `brief-58` tag (at `df94f08d80a22adc6b88a49d3b3176166dd02cf8`) and verify both with `git ls-remote`. For this brief's own tag `brief-59`: create it locally at the end, **do not push** until the reviewer asks.

## T0. Housekeeping (own commit)

Commit `specs/math-atlas-brief-59.md` unchanged.

## Workstream 1. Koukoulopoulos — is the type-II route already available? (own commits)

Extract Theorems 26.4 and 26.6 of Koukoulopoulos GSM 203 into `docs/sg_character_large_sieve.md` §15, completeness standard of Briefs 56/58, every step with exact citations. Record, for each theorem:

- The exact coefficient and sequence hypotheses.
- Whether the coprimality restriction is inside the equidistribution input.
- The required modulus and uniformity ranges.
- Every use of prime distribution or Siegel–Walfisz.
- Whether the proof is complete or delegates any essential estimate — and where it delegates to.

Then the comparison — the heart of the workstream. **Do not assume the route is complete modulo Siegel–Walfisz; establish or refute it term by term.** Produce the hypothesis-by-hypothesis table: each non-elementary hypothesis of Theorem 26.6, the exact input shape it requires, and what the project's eventual distribution inputs (the Chen/Siegel–Walfisz interface as pinned in §14) supply. The critical question, verbatim:

**Can the project discharge every non-elementary hypothesis of Theorem 26.6 using the distribution inputs it already needs for Chen's theorem?**

If yes, this frame may bypass the missing Harper argument entirely. If the answer is partial, name exactly which hypotheses fail to match.

## Workstream 2. What does well-factorability buy? (own commits)

Potentially the most important conceptual workstream. Do not merely establish that the project has well-factorable coefficients — trace exactly where their convolution representation enters the type-II argument. Answer, with exact citations at each point:

- Which factor is associated with the prime variable?
- Which factor is summed over moduli or divisors?
- Does the factorisation permit rearrangement before taking absolute values?
- Does it provide cancellation or merely reduce multiplicities?
- Which hypotheses from Iwaniec 1980 and Matomäki–Shao 2017 are actually consumed?

The distinction between a general sequence and a well-factorable sequence could be decisive: the dilation obstruction of §14.4 Piece 4 is stated for general sequences, and convolution structure is exactly what the classical type-II literature exploits. Record precisely whether and where well-factorability defeats the dilation problem.

## Workstream 3. The bounded Harper reconstruction test (own commit)

The `log³Q` slack changes the status of the Brief-55 obstruction. Test on paper, in bounded time, with numerical evidence diagnostic only:

1. Whether the divisor-multiplicity loss can be absorbed by one logarithm.
2. Whether dyadic decomposition accounts for another.
3. Whether the existing L2 estimate (`Σ1/φ ≪ log Q`, machine-checked Brief 54) supplies the remaining logarithm.
4. Whether the resulting bound is uniform in all parameters required by the theorem.

**The decisive output is an explicit inequality, not a favourable numerical ratio.** If it closes on paper, Harper reconstruction remains viable — record the arrangement sketch. If not, document the exact residual: which loss, at which step, by how much. No Lean work; this is paper-level arrangement analysis, and understanding-by-proving remains a finding, never an undertaking.

## Workstream 4. The additive route — bounded confirmation or rejection (own commit)

Brief 55 excluded one particular arrangement, not the whole additive approach. Give the route one bounded attempt using the actual part-2 hypotheses: can the additive large sieve and the class-energy formulation (the §14.8 structural finding — `qV(q) = Σ_{d|q}H(d)`, coprime additive energies, the Ramanujan off-diagonal question) exploit the equidistribution input without recreating the same logarithmic loss? Binary deliverable: closed arrangement or documented kill, with the exact obstruction if killed. No Lean work.

## Workstream 5. The decision, with evidence (own commit)

**Entry condition: WS1–WS4 complete.** Produce the decision table in §15 — exactly one row marked:

| outcome | consequence |
| --- | --- |
| Koukoulopoulos + SW inputs suffice | adopt the K-frame |
| well-factorability resolves the dilation problem | adopt the structured Chen/type-II frame |
| Harper reconstruction closes within the logarithmic budget | retain the H-frame |
| additive route closes | adopt the additive frame |
| none closes | register the exact missing analytic input; no premature formalisation |

The outcomes are not exclusive a priori — if more than one closes, the tie-break rule is the reviewer's, verbatim: **do not choose a route based on the amount of existing Lean code it reuses. Choose based on the weakest assumptions, exact theorem strength, and shortest defensible path to the Chen input.** Record the comparison under exactly those criteria: assumptions, strength, path length — the reuse inventory may be reported for information but must not enter the decision.

## Workstream 6. Freeze (own commits)

1. Notebook Brief-59 section: an audit and decision, not a proof; nothing distributional is proved; the honesty frame in full.
2. Route pointer; README one accurate sentence; INDEX and obligation register updated. No new obligations are expected; if the decision requires registering or adjusting one, compile-only `Prop`s with the fingerprint discipline of earlier briefs.
3. Full `check.sh`; report `CHECK_EXIT`. No Lean file is modified in this brief — the fingerprints must verify unchanged piecewise.
4. Local tag `brief-59`. Do not push.

## The Harper question — report deliverable only

Include in the final report a draft of a short, technically precise question to Adam Harper asking how Theorem 7.2 part 2 is proved — one paragraph, the exact missing step named, no implication that a proof is owed and no assumption that a simple explanation exists. **The draft is a deliverable of the report, nothing more**: sending anything requires the reviewer's explicit approval and an available channel, and is not this brief's act.

## Constraints

- **No Lean file is created or modified anywhere in this brief** — the hard gate. All four workstreams are literature extraction and paper-level analysis.
- Every step cites exact pages and theorem numbers; nothing from memory or secondary summary.
- No edit to any fingerprint-pinned declaration or frozen document.
- Small green commits. Nothing pushed except Step 0.

## Out of scope

- All formalization — the proof briefs this decision scopes.
- Vaughan's identity — deliberately: it proceeds as a separate independent brief (useful across all competing routes, finite algebra, certain progress), with its commits and dependencies kept entirely separate so the frame decision is not entangled with it.
- Siegel–Walfisz itself, the BV assembly, the well-factorable gluing formalization.

## Report

Per workstream: what each source contained with exact references; the WS1 hypothesis-by-hypothesis comparison table in full; the WS2 answers to the five convolution questions verbatim; the WS3 explicit inequality or exact residual; the WS4 binary verdict; the decision table with the marked row and the criterion-by-criterion comparison; the draft Harper question; stalls, access problems, deviations; freeze results.

## Rules (unchanged)

- Do not post anything anywhere. No public claims, no "novel"/"new"/"discovery" wording in committed text.
- Scratch files live only inside the repository at gitignored paths (`tmp/`).
