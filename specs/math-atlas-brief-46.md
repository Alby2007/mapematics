# Math Atlas: Brief 46

Assessment: the external linear-sieve formalizations, and what they change for the tier-2 route

This is a **research and audit brief**, not a theorem-proving brief. Brief 45's cross-system audit found that the Rosser–Iwaniec linear sieve — the route document's centerpiece missing input — appears to exist externally in the LeanPool project. Before any planning counts on that, the project needs to know what is actually there. **No Lean code is written in this brief, nothing is copied from anywhere, and the project library is not touched at all.** The deliverable is one document answering: *what does the external linear-sieve formalization actually contain, what does it depend on, can it be trusted as existing mathematics, and what does it change for the tier-2 route?*

## Step 0. Push Brief 45 (do this first, own step, no code changes)

Brief 45 is complete and reviewed, but `master` is 8 commits ahead of `origin` and the tag `brief-45` exists only locally.

1. Check `git status` is clean, and `git log --oneline origin/master..master` lists exactly the eight Brief 45 commits (`361c2a7` … `9cb2485`).
2. `git push origin master` (a normal push; never force).
3. `git push origin brief-45` (the tag, pointing at `9cb2485bc4e48d9ab4d08c62e471ddd1a4f2a414`).
4. Verify with `git ls-remote origin refs/heads/master refs/tags/brief-45`. Report both hashes. If any push is rejected, stop and report. Do not rebase, amend or force anything.

For this brief's own tag `brief-46`: create it locally at the end, **do not push** it until the reviewer asks.

## T0. Housekeeping (own commit)

Commit `specs/math-atlas-brief-46.md` unchanged.

## Workstream 1. Inventory: what is actually in the LeanPool linear sieve (own commit)

Clone the LeanPool linear-sieve repository (the audit recorded `github.com/jasondavies/iwaniec-linear-sieve`, mirrored in `LeanPool/lean-pool` — establish which is canonical) into a gitignored scratch path inside the repository. Document in `docs/sg_extern_linear_sieve.md`:

1. **Exact coordinates.** The repository URL cloned, the commit hash checked out, the Lean toolchain version, the mathlib revision, and the revision of every further dependency. Nothing in the assessment is meaningful without these pinned exactly.
2. **Provenance and structure.** Author, dates, commit count, size, the project card's own description of how it was produced (the audit recorded: definitions, statements and proofs produced by AI agents under the author's supervision — quote what the repository itself says).
3. **Licensing, with care.** Name the repository's license file and quote its terms — **and separately the licenses of its dependencies**; the repository being permissively licensed says nothing about what it vendors. An absent license is **not** permission to reuse: copyright remains with the relevant rights holders, and unlicensed source is not reusable implementation material. State plainly what the licensing facts do and do not permit: studying the mathematical ideas and independently formalizing published mathematics is always fine; copying implementation material is gated entirely on what the licenses actually say.
4. **Isolation.** All experiments in an isolated gitignored directory. No symlinks, no shared source files, no path overlap with the main project — the clone must be incapable of contaminating the project's own build.
5. **The build.** Whether it builds as-is at its own pin on the project's machine, in scratch, without modifying anything of ours. Record the exact outcome. If it does not build at its own pin, that fact matters; do not fix their project.
6. **The theorem inventory.** The actual main theorems, listed by declaration name: the Rosser sieve supports `D±`, the pointwise sieve property, the sieve functions `f`/`F` and their delay-differential equations, the linear sieve upper/lower bound theorem itself, the remainder form, and the Jacobsthal application the audit mentioned. For each: the exact statement shape, in the document, quoted from the source.
7. **Which paper it implements.** The audit said "Iwaniec's 1971 paper *On the error term in the linear sieve*". Verify exactly which paper or papers the formalization follows (the well-factorable error form is associated with Iwaniec's 1980 *A new form of the error term in the linear sieve* — the route document cites the 1980 paper via [FI2010] Theorems 12.19/12.20). Determine precisely which remainder form the formalized theorems have: the classical `Σ_{d≤D} |r_d|` form, or a well-factorable form, and exactly how the level and the sieve parameter enter.
8. **The dependency surface — logical, not just engineering.** What it imports: its own files, mathlib at its pin, and the vendored PrimeNumberTheoremAnd inputs the audit mentioned (strong PNT, Mertens). Distinguish carefully: **a project can build successfully while importing results that rely on axioms or assumptions elsewhere in its dependency closure**. The scan for `sorry` / `axiom` / `native_decide` / weakening `set_option`s must therefore cover the full dependency closure actually imported — including the vendored inputs and their own upstream assumptions — not merely the repository's own tree. For the vendored inputs: are they proved at their source or assumed? Report exactly.

## Workstream 2. The fidelity audit (own commit)

The kernel checks proofs, but nothing checks that the *statements mean what the literature means*. A Lean theorem can be perfectly valid while being substantially weaker than the theorem a reader thinks it represents. That is this workstream, and it is the heart of the brief.

1. **The comparison table, mandatory.** Take the two or three main theorems (the pointwise sieve property; the linear sieve upper/lower bounds) and compare them against the literature statements — Iwaniec's paper if accessible, otherwise [FI2010] Theorems 12.19/12.20 or Nathanson's Jurkat–Richert theorem 9.7 — in a table with these rows, each cell quoting exact source on both sides:

   | Dimension | Formalised statement | Published statement | Assessment |
   |---|---|---|---|
   | Quantifiers | exact source | exact source | equivalent? |
   | Density assumptions | exact hypotheses | exact hypotheses | equivalent? |
   | Main term | exact expression | exact expression | equivalent? |
   | Remainder | exact expression | exact expression | equivalent? |
   | Uniformity | exact ranges | exact ranges | equivalent? |
   | Dependencies | actual assumptions | required mathematical inputs | equivalent? |

2. **Definitions must be expanded before comparing.** Comparing theorem signatures without unfolding the definitions of the density hypothesis, well-factorability, the remainder terms and every custom predicate can produce a false impression of equivalence. Every predicate appearing in the table cells is expanded to its definition first; the comparison happens on the expanded forms. Record the expansions in the document.
3. **Remainder shape matters.** A remainder estimate that looks superficially similar may be insufficient for Chen's application. The comparison of the remainder row must say exactly what the formalized form does and does not control, not merely that it is "a sum of error terms".
4. **The sieve functions.** Are `f`/`F` defined by the correct delay-differential system, and is the correctness *proved* or encoded? Is anything about them assumed rather than derived?
5. **What the Jacobsthal application demonstrates.** Whether it exercises the lower-bound direction in a way that evidences the full machine.
6. **Verdict — one of exactly three, no intermediate wording:**
   - **Full-strength**: the statements are the linear sieve as the literature knows it, at full strength for dimension 1;
   - **Weaker — exactly how**: each weakening or shape difference named individually;
   - **Unassessable — exactly why**: what could not be read or compared, and what would be needed.

## Workstream 3. The gap analysis (own commit)

Even taking the best verdict of Workstream 2, map what remains missing for the tier-2 route, updating the route document's missing-input list (§4.5 of `docs/sg_lower_bound_route.md`). Answer in the document:

1. **Keep the layers separate.** The analysis must distinguish explicitly: (a) the combinatorial sieve core; (b) the linear-sieve estimates; (c) the distribution estimates; (d) the well-factorable remainder machinery; (e) the Chen-specific weighting and switched sums. The cost model changes **only** where the external work genuinely replaces something — and the document must say, item by item, which layer (if any) the external project actually covers.
2. **BV remains the rock.** A successful audit of the sieve machine does not reduce the estimated cost of the distribution estimates by anything. State this plainly in the document; it is the single most important line in the gap analysis.
3. Node by node: the distribution inputs (Bombieri–Vinogradov in well-factorable form), Siegel–Walfisz, the large sieve, the type-II switched-sequence instances, the weighting assembly (which this project already has in conditional form — do not double-count it as missing), the SG-instance transfer, the singular series. Which of these does the external project or its vendored dependencies *also* affect — does anything in its dependency surface touch the analytic inputs, or is it all sieve-combinatorial?
4. Does the remainder form the external project provides match what the Chen application needs (the well-factorable level-`1/2` application of Hypothesis 6.3 in [MS2017])? If it provides only the plain remainder, estimate what the refinement costs.
5. The ecosystem state re-examined: has anything else relevant appeared or landed since Brief 44's inventory (mathlib PR #41394 on Mertens — merged or not; the BV satellite's progress; anything new in LeanPool or PNT+)? Factual, dated.
6. **The exponent-16 question, as a separate item**: does the external project contain anything that could help improve the project's elementary prime-reciprocal input `primeReciprocalSum_le_eight_log_log_add_twenty`? Do not assume the answer is yes merely because it formalizes sieve theory — sieve machines and explicit Mertens inputs are different mathematics. Answer yes/no/with-what-evidence.

## Workstream 4. The options document (own commit)

The decision-framing section of `docs/sg_extern_linear_sieve.md`. The honest spectrum — all five options presented without ranking, each costed:

| Option | Approach | Principal consideration |
|---|---|---|
| 1 | **Ignore** — formalize the linear sieve in this project independently (the route document's original Brief B) | Preserves independence and existing architecture; cost estimate using Brief 45's calibration |
| 2 | **Reference-guided formalisation** — same theorem, own proofs, reading their structure where the mathematics is hard | Learn from the external implementation without importing its code; costs nothing in provenance |
| 3 | **Port** — copy implementation into the project | Gated absolutely on the licensing facts of Workstream 1; even if licensed, the provenance question (AI-generated, community-unreviewed, different mathlib pin) and what the project's own standards would require before accepting it, stated plainly |
| 4 | **Depend** — consume it as a library dependency | Introduces an external dependency and its maintenance obligations; version-fragility and provenance costs stated honestly |
| 5 | **Defer** — continue with the existing programme until the ecosystem matures | The upper-bound track is finished, tier 1 delivered; what pausing costs and what it preserves |

The document does not make the decision — it costs the options. End with an updated tier-2 total estimate under each option, in the route document's calibration style, respecting the Workstream-3 constraint: the total moves only where something is genuinely replaced.

## Workstream 5. Documentation and freeze (own commits)

1. Update `docs/sophie_germain_notebook.md` with a short Brief-46 section: the assessment existed, its verdict in two sentences, no claims beyond it.
2. Update `docs/sg_lower_bound_route.md` minimally: a dated note pointing at the assessment, nothing rewritten — the route document's assessments stand until a future brief revises them deliberately.
3. README status block to `brief-46`, one accurate sentence.
4. **No Lean changes in this brief**: no new `.lean` files, no fingerprint, no closure changes. Confirm `git diff brief-45 HEAD -- lean` is empty. Run the full `check.sh` at the final state anyway and report `CHECK_EXIT`.
5. Remove the cloned external repository from the scratch path before the final commit, or confirm it is gitignored — nothing external is committed, ever.
6. Create the local tag `brief-46` at the final commit. Do not push it.

## Constraints

- No copying of any external code into the project, in any workstream, in this brief — assessment only. Reading is fine; quotation of statements into the audit document is fine; reuse of implementation material is not.
- No use of the external project as a dependency, even experimentally inside the project's own tree.
- The fidelity verdict must come from reading the actual statements with definitions expanded, never the project card, the documentation site, or any summary — including this spec's own summary of what the audit said.
- Source rules as before: citations opened and read; unreviewed or AI-generated material flagged as such; the provenance facts stated plainly but without disparagement — the question is what exists and what it costs to trust, not who wrote it.
- Licensing statements factual and careful: no legal advice, just what the files say and what that plainly permits or does not.
- Small green commits. Nothing pushed except Step 0.

## Out of scope

- Any theorem proving, any porting, any use of the external sieve.
- Any decision about which option to take — the document costs options; the user decides.
- The mathlib upgrade question, except as a noted item.
- Implementing the exponent-16 upgrade — assessment of whether help exists externally is in scope; doing the work is a separate brief.

## Report

Per workstream: the exact coordinates, the build outcome, the licensing facts, the theorem inventory with exact statements, the comparison table and its verdict, the gap analysis conclusions layer by layer, the exponent-16 answer, the options costing, all stalls and deviations, and the freeze/audit results.

## Rules (unchanged)

- Do not post anything anywhere. No public claims, no "novel"/"new"/"discovery" wording in committed text.
- Scratch files live only inside the repository at gitignored paths.
- If a workstream item cannot be completed as specified, stop at that item, document the exact obstruction, and finish what the spec permits. Do not improvise a weaker substitute silently.
