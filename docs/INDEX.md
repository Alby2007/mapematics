# Documentation index

This file classifies every document in `docs/` so a reader can tell what is
current, what is frozen, and what is superseded. The project convention:
documents frozen at a brief's end are never edited; post-publication errata
live in `corrections.md`. Brief protocols and acceptance criteria are not
here — they are in `specs/math-atlas-brief-*.md`. The narrative overview is
the repository `README.md`; paper drafts are in `paper/`.

> **Track note (2026-12-23, gt-brief-01).** This repository is the
> group-theory-paper track forked from `mapematics` at `c6721a0`; the sieve
> track is fossilized here and the group-theory development fossilized
> upstream (the contract is in `AGENTS.md` and the `README.md` top note).
> This track's briefs are `specs/gt-brief-*.md`. Documents the gt track
> adds to `docs/` are registered below in their classification as they
> appear, marked with their `gt-brief-NN` origin; everything else in this
> index is the upstream snapshot and describes the shared history.

## Living documents — read these first

Updated as the project moves; they track the current state.

| file | role |
|---|---|
| `gt_dependencies.md` | gt-brief-01 — the group-theory track's first living extraction document: the line-by-line extraction of the two cited-but-unformalised dependencies of Corollary 2 (HLM arXiv:1901.09662, the second-maximal-groups bound; HLM arXiv:1905.12291, Theorem A), the consumption map with both sites typed in project notation, the reuse inventory and orphan accounting, the elementary-attack check, and the decomposition into the two scoped proof briefs (gt-brief-02/03) with costing and the named-lemma gap list. Nothing proved; paper-level scoping. Carries dated additive status notes recording the gt-brief-02 discharge of the odd-order second-maximal inequality (`thm9StatementOdd_proved`), the gt-brief-03 discharge of Theorem A part (1) at `q = 3`, the gt-brief-04 assembly of Corollary 2 itself, and the gt-brief-07 closure of the `q = 2` case of [4]'s Theorem 9 (`thm9Statement_proved`, the unscoped statement). |
| `gt_711_extraction.md` | gt-brief-06 — the extraction of the exact-upper-bound paper (HLM arXiv:1610.03669v1, the `7/11` theorem, [12]-in-[4]): the upper-bound core (Theorems 1, 3, Proposition 2) line by line with strictness accounting and the parity audit, the solvability stratum at statement level marked out of scope, the consumption map onto the unscoped `Thm9Statement`, the reuse inventory verified against the codebase, the external-input verdicts, and the costed decomposition. Nothing proved; documentation only. A dated gt-brief-07 status note at its head marks the §5.6 gap list discharged in full (Theorems 1 and 3, Proposition 2, and the unscoped `Thm9Statement` machine-checked). |
| `sophie_germain_notebook.md` | The reading guide and endpoint inventory for the Sophie Germain track: every public `piSG` endpoint, the Brun lower-bound endpoints, conditional statements, and honesty framing. Currently through Brief 77. |
| `STATUS.md` | The one-page status summary (Brief 68, current at Brief 80): the unconditional results, the conditional results with exactly the named hypotheses each assumes (copied from the machine-checked obligation baseline), the table of named hypotheses with their statuses, the paper map, and what is not claimed. |
| `theorem13_2_plan.md` | Brief 68 — the proposed brief-by-brief plan for formalising Koukoulopoulos' Theorem 13.2 in the case the project uses, with the mathlib inventory it rests on; Brief 69 added the status after Briefs A and B and the reviewer's replacement of C–E; Brief 70 marked it complete, with D–E not needed. A plan, not a result. |
| `chen_positivity_plan.md` | Brief 71 — the proposed brief-by-brief plan from the Siegel–Walfisz distribution layer to a Chen-type endpoint for `2p + 1` (the elementary layer, the fundamental lemma and a first positive count, the rigorous margin, the linear sieve as a named textbook theorem, the switched sums). A plan, not a result; the source extraction is §28.2 of `sg_character_large_sieve.md`. Its status after Brief 72 (the merged Briefs 72–73), after Brief 73 (the margin) after Brief 74 (the linear-sieve registration, the main and small terms, and a revised plan for Brief 75) after Brief 75 (the switched sums, the dyadic chain and Brief 76's task) and after Brief 76 (the switched distribution from Siegel–Walfisz; what remains is the linear sieve and Siegel–Walfisz themselves) is appended. |
| `linear_sieve_plan.md` | Brief 77 — the brief-by-brief plan for proving `linearSieve_obligation` (Rosser's weights, the functions `f_n`, `F` and `f` and the constant `2e^γ`, the main terms, the assembly), with sizes and risks; the full blueprint is §34.2 of `sg_character_large_sieve.md`; the Stage-D range was corrected to `ε ⩽ 1/150` in Brief 78. A plan, not a result. |
| `corrections.md` | The append-only corrections register for frozen documents. Brief 68 added the full GSM 203 page-citation table. |
| `sg_character_large_sieve.md` | Briefs 51–80 (the label read 51–53 until Brief 68) — the character large sieve: the transfer-route audit (Brief 51, nothing proved), the construction plan, and the machine-checked transfer itself (Brief 52) — character large sieve at the relaxed constant, the transfer as implication, conductor reorganization; the level-of-distribution classification and the Siegel–Walfisz ineffectivity wall. Brief 53: the re-costing audit of the coprime large sieve and the machine-checked coprime reduction — variance identity in exact classical form, imprimitive expansion — with the documented fracture at the arithmetic inputs. Brief 54: the consumption audit (§10) and the machine-checked arithmetic inputs — every row of the consumption table at exact strength, the assembly the sole remaining gap. Brief 55: the assembly attempted, closed in documented fracture — the intrinsic logarithm of per-level divisor expansions (§12). Brief 56: the literature extraction (§13) — no sieve-based classical proof of the variance form exists because the statement is elementary (five lines of Cauchy–Schwarz, verified); the re-fixed `q`-weighted target registered as an unproved `Prop`; the Brief-53/54 machinery honestly orphaned for this target. Brief 57: the obligation discharged — `coprimeVarianceLargeSieve_holds`, elementary. Brief 58: the deep-half extraction (§14) — part 2's proof exists in no accessible source; the additive template and Proposition 7.4 extracted line by line; exactly one missing step named; the frozen bilinear obligation faithful but not consumable through written proofs; re-scoping with the reviewer. Brief 59: the frame decision (§15) — the K-frame adopted on evidence; Theorem 26.6 extracted completely (zero distribution inputs); convolution factorization defuses the dilation obstruction; Harper reconstruction structurally obstructed at the literal input; additive route killed; input interface re-pinned restriction-aware well-factorable.Brief 60: the typed K-frame interface (§16) — compile-only contract, dependency map, exact assembly audit (Iwaniec 1980 read direct), separated costing, first-theorem candidate named. Brief 61: the proof of Theorem 26.6 machine-checked (§17) — the type-II character-sum estimate in the form the arrangement gives, explicit constant 150; the frozen obligation not discharged, the bracket discrepancy recorded. Brief 62: the correction-and-audit brief (§18) — the corrected type-II obligation registered alongside the frozen one and discharged at the same explicit constant; the consumption re-audit at the true bracket, all sites surviving; the frozen obligation superseded, not discharged. Brief 63 (§19): the source extraction, then Vaughan's identity, the dyadic decomposition of `Λ♭` and Corollary 26.7 (constant 1800), machine-checked; exact algebra and a general-sequence inequality, no distribution estimate. Brief 64 (§20): the source extraction, then the type-I half — Theorem 26.2, Corollary 26.3 and (26.7)/(26.9) with explicit constants, machine-checked; elementary, no prime-distribution content. Brief 65 (§21): the source extraction, then the Bombieri–Vinogradov assembly for `Λ` in the `Δ_Λ` form, machine-checked **conditional on `smallConductorInput_obligation`**, which stays open; the explicit reduction is unconditional. Brief 66 (§22): the source extraction (Corollary 13.4, Theorem 26.4's sketch, Theorem 24.3), the registration of Corollary 13.4 as `corollary13_4_obligation`, and the machine-checked reduction of the small-conductor input to it; Bombieri–Vinogradov is now **conditional on Corollary 13.4**, which is not proved. Brief 67 (§23): the source extraction (Theorem 13.2's setting and proof inputs, the proof of Corollary 13.4, Theorem 12.1 against `siegelWalfisz_obligation`), the registration of Theorem 13.2 at κ ∈ {0, −1} as `theorem13_2_obligation`, and the machine-checked proof of Corollary 13.4 from it and Siegel–Walfisz; Bombieri–Vinogradov is now **conditional on Theorem 13.2 and Siegel–Walfisz**, neither proved. Brief 68 (§24–§25): the machine-checked obligation audit and its reconciliation with the registers, the paper-map differences, the documentation-hygiene record, and the extraction of the proof of Theorem 13.2 with the mathlib inventory; nothing proved and no status changed. Brief 69 (§26): `Λ_f`, `τ_f` and §14.1, Exercise 14.8 with the constant linear in `M`, and the case `κ = 0` of Theorem 13.2, all machine-checked and unconditional; `theorem13_2_obligation` stays open. Brief 70 (§27): the Prime Number Theorem with log-power error and the Möbius bound from Siegel–Walfisz, the case `κ = −1`, and the Bombieri–Vinogradov theorem for `Λ` **conditional on Siegel–Walfisz alone**; `theorem13_2_obligation` reduced, not proved. Brief 71 (§28): Bombieri–Vinogradov for the Chen sequence `2p + 1` from Siegel–Walfisz, three Chen distribution obligations reduced, and the positivity extraction. Brief 72 (§29): GSM 203 Axioms 1–3, Theorems 18.11 and 19.1 and Corollary 18.13 at the page, the fundamental lemma (unconditional), and the positive count and `Ω(2p + 1) ⩽ 7` **conditional on Siegel–Walfisz**; `nonConcentration_obligation` proved (degenerate instance). Brief 73 (§30): [MS2017] pp. 16, 30–33 at the page, and Chen's constant comparison `M(1/1000) ⩾ 1/100` machine-checked, unconditional, with the closed forms checked against the sieve-function system; by itself not positivity of Chen's weighted sum. Brief 74 (§31): the linear sieve at GSM 203 p. 202 and [MS2017] pp. 13–16, 29–33 at the page, `linearSieve_obligation` registered with its fidelity reading, and the main and small terms of Chen's sum **conditional on the linear sieve and Siegel–Walfisz**; no positive Chen-weighted count. Brief 75 (§32): [MS2017] pp. 15–16, 30–33 at the page, `switchedDistribution_obligation` registered with a numerical sanity check, the switched density from Siegel–Walfisz with explicit constants, the switched sieve, and a `P₂` endpoint for `2p + 1` **conditional on the linear sieve, Siegel–Walfisz and the switched distribution**, none proved; the analogue of Chen's theorem for `2p + 1`, known, formalised. Brief 76 (§33): the paper proof of the switched distribution from Siegel–Walfisz, a Bombieri–Vinogradov bound for window convolutions (unconditional, its small-conductor input a hypothesis), and `switchedDistribution_obligation` derived from Siegel–Walfisz, so the `P₂` endpoint for `2p + 1` is **conditional on the linear sieve and Siegel–Walfisz** only, neither proved; known, formalised, not new. Brief 77 (§34): the sources for the linear sieve (Motohashi unavailable; Kumchev–Tolev, Lichtman and Bordignon–Johnston–Starichkova on arXiv, at the page), the blueprint from Rosser's weights to `linearSieve_obligation`, and Rosser's weights with their sandwich property and the reduction to `G±`, machine-checked and unconditional; no obligation changed status. Brief 78 (§35): the functions `h`, `H` and `f_n` of Bordignon–Johnston–Starichkova, their bounds, support, recursion and decay, machine-checked and unconditional. Brief 79 (§36): `𝔽` and `𝕗` as series, the integral system, the limits and `𝕗(2) = 0`, machine-checked and unconditional; no obligation changed status. Brief 80 (§37): `A = 2e^γ` and the match of `𝔽`, `𝕗` with the registered closed forms on `[1, 5]` and `[2, 6]`, machine-checked and unconditional; no obligation changed status.|
| `sg_lower_bound_route.md` | Brief 44 — the route analysis from sieve upper bounds to a Chen-type almost-prime theorem (the tier table, the literature verification, the cost accounting), extended by the rolling bridge notes 4.5a–4.5z, 4.5aa–4.5ae appended at each subsequent brief, currently through Brief 77. |

## Topic documents — the current reference for their subject

Each is the permanent writeup of the brief that produced it; the content is
fixed to that brief's era but remains the correct reference for its topic.

| file | topic |
|---|---|
| `sg_chen_bridge.md` | Briefs 48/48a/49 — the obligation-level audit of the analytic inputs of a Chen-type theorem: every obligation named, the decomposition algebra, the unconditional exception bound, the typed gap where the linear sieve is missing, the degenerate-decomposition resolution, and the exception-dominance closure. |
| `sg_large_sieve.md` | Brief 50 — the additive large sieve inequality, machine-checked: the proof-strategy audit, the constant decision (relaxed `πN + Q²`), the construction record, and the downstream-consumption note for the character form. |
| `sg_l3_transformation.md` | Brief 49 — the specification (not implementation) of what exact theorem turns the well-factorable distribution estimates into the four L2 sieve-output hypotheses: four instantiation chains, the DDE cost separation, the reuse matrix, the priced fork. |
| `sg_brun_sieve.md` | Brief 45 — Brun's pure lower-bound sieve in dimension 2, machine-checked; why the exponent is 16. |
| `sg_mertens_refinement.md` | Brief 47 — the explicit prime-reciprocal bound at leading constant exactly 1 and the recovery of the classical exponent-2 Brun rate. |
| `sg_extern_linear_sieve.md` | Brief 46 — assessment of the external LeanPool linear-sieve formalisation: contents, trustworthiness, consequences for the tier-2 route. |
| `sg_denominator_study.md` | Brief 39 — the exact-`p` denominator refinement at `p = 2, 3` and the small coefficient-loss analysis. |
| `sg_loss_ladder.md` | Brief 41 — the denominator loss ladder: exact tables, missing-mass decomposition, capture arithmetic. |
| `sg_family_bound.md` | Brief 42 — the `2^a 3^b m` family capture of nonsquarefree denominator mass. |
| `sg_remainder_study.md` | Brief 40 — the divisor-remainder study behind the `S6(y) ≤ y·Q₆(log y)` input. |
| `sg_dependency_closure.md` | Brief 38 — the proof-term dependency closure tooling for the all-range endpoints. |
| `mathlib_readiness.md` | Brief-43-era assessment of which upper-bound sieve infrastructure is generic enough for mathlib preparation; predates the analytic track of Briefs 50 onwards. |
| `frontiers_v4.md` | Status of the arithmetic frontier of the general-`q` theorem: the index condition `IC(q)`, certified to `q ≤ 10^8` externally, open in general. |
| `aai_proof_map.md` | Maps the AAI paper proof (via the Marques dissertation reproduction) to the Lean development. |
| `thm31_proof_map.md` / `thm31_source.md` | Maps the HLM Theorem 3.1 proof to `lean/PsiQ2/Thm31.lean`, with source provenance. |
| `schema.md` | The human-readable contract of the atlas pipeline graph schema (machine-readable rules: `schema/models.py`). |

## Frozen records — never edited, errata in `corrections.md`

| file | what it froze |
|---|---|
| `findings.md`, `findings-2.md` … `findings-16.md` | The contemporary writeups of Briefs 1–16 (concept graphs, alignment, generalisation testing, the invariant atlas). `findings-*-corrections.md` and `findings-9-retest.md` are their frozen companion pieces. |
| `sg_paper_facts.md` | The Brief 43 verified fact sheet: every claim pinned to a verification command at tag `brief-42`. |
| `brief40_baseline.md` | The Brief 40 T0 baseline record frozen at tag `brief-39`. |
| `decisions.md` | The decision log of the atlas era, Briefs 1–16b. Not updated for later briefs. |
| `history-rewrite.md` | The record of the 2026-12-16 pre-publication history rewrite. |

## Superseded — retained for provenance, banners in place

| file | successor |
|---|---|
| `frontiers.md` | `frontiers_v4.md` (the `NT(q)` frontier is subsumed by the weaker index condition `IC(q)`). |
| `sophie_germain_gap.md` | `sg_lower_bound_route.md` and `sg_chen_bridge.md` (the early literature map, written before the lower-bound programme existed; still useful for its reference list). |

## Brief working documents — point-in-time data

Survey and scan outputs of individual briefs. Accurate as of their brief;
not updated when later briefs sharpen the picture.

| file | contents |
|---|---|
| `brief24_survey.md` | Brief 24 exact-rational survey data. |
| `brief25_sg_survey.md` | Brief 25 `SGCondition` survey over primes to `10^6`. |
| `brief26_transition.md` | Brief 26 extremal-family transition data. |
| `brief27_ties.md` / `brief28_ties.md` | Briefs 27–28 tie-separation analysis: what is formalised, what remains open. |
