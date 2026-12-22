# Math Atlas: Brief 56

The classical proof of the coprime large sieve — acquisition, faithful extraction, and re-targeting

This is a **literature and audit brief: no proof of any arrangement step is attempted.** The premise that the canonical proof text was access-blocked is false: Montgomery–Vaughan, *Multiplicative Number Theory II: Primes and Sieves* is freely distributed by the authors at `personal.science.psu.edu/rcv4/Vol2/Vol2.pdf`, and the original Montgomery–Vaughan 1973 large-sieve paper and Vaughan's lecture notes sit on the same page. Two sessions of arrangement reconstruction have established precisely what is unknown — the correct arrangement, which must exploit character-averaged mass conservation and cannot pass through per-level divisor expansions (§12.8) — and the project now reads it rather than guessing further. Nothing in this brief is a theorem; nothing distributional advances; the honesty frame is unchanged.

## Step 0. Push the preceding state

Verify `git status` clean. `git push origin master` (never force) — master carries the Brief-55 commits through `b280689` plus review-side commits through `505c354`; if rejected, stop and report. Verify with `git ls-remote`.

## T0. Brief-55 closeout and housekeeping (own commits)

Brief 55 ended in fracture and never received its WS4 documentation. Do it now, exactly as its spec required:

1. Notebook Brief-55 section, strict honesty frame: the coprime large sieve part 1 is unproved; the expansion arrangement is documented as structurally insufficient (the divisor-chain logarithm is intrinsic — §12.8 Finding 2); the theorem is numerically confirmed at the exact shape; the correct arrangement is being taken from the classical literature. No Bombieri–Vinogradov estimate exists; the Brun survivor lower bound remains the project's only unconditional lower-bound result.
2. Route pointer; README one accurate sentence; obligation register unchanged in substance (nothing discharged, nothing new).
3. **No `FINGERPRINT_brief55.txt` is created** — Brief 55 added zero new Lean declarations; verify this is literally true (`git diff` on `lean/` across the brief's range empty) and record the verification in the commit message.
4. Local tag `brief-55` at `b280689`. Do not push it yet.
5. Commit `specs/math-atlas-brief-56.md` unchanged.

## Workstream 1. Acquisition and location (own commit)

1. Download Montgomery–Vaughan Vol. 2 from the authors' page into `tmp/` (**do not commit it** — copyright; `tmp/` is gitignored). Record provenance and date in the audit doc. Also fetch the 1973 Montgomery–Vaughan large-sieve paper and any Vol. 1 large-sieve chapters available there.
2. Locate the coprime/variance-form large sieve for general sequences and **its complete proof**. Record exact theorem numbers and page numbers. If Vol. 2's treatment omits the variance form or its proof, escalate in order: Montgomery–Vaughan Vol. 1, Koukoulopoulos GSM 203 (the paper's reference 13 — check access), the Barban–Davenport–Halberstam original papers, a scan of Montgomery's *Topics* (1971). The escalation and what each source does or does not contain is recorded.
3. Read Harper's Theorem 7.2 consumption sites again with the correct weight now known: how exactly is part 1 consumed inside the proof of part 2, and part 2 inside Proposition 7.4?

## Workstream 2. The faithful extraction (own commit)

Append §13 to `docs/sg_character_large_sieve.md`: the complete classical proof, written out line by line in the project's own notation, every step named, with exact theorem/page citations for each step. **Complete means complete**: the extraction is not done until it contains the full reconstructed inequality chain — every summation index, weight, range and constant written down exactly as the literature has them, from the first manipulation to the final estimate. **If the classical proof passes through an intermediate estimate that does not immediately match the project interface, that estimate is recorded first, exactly as it stands** — do not jump straight to a convenient final proposition, and do not paraphrase an intermediate step into a shape the project happens to want. The §12.8 findings are the reading guide — the extraction must answer, explicitly:

1. **Where does mass-averaging happen before truncation?** Finding 3 says the correct arrangement exploits character-averaged induced-mass conservation; identify the exact step where the classical proof averages rather than expands.
2. **How is coprimality detected without per-level divisor expansions?** Finding 2 says any per-level expansion carries an intrinsic logarithm; identify the classical mechanism that avoids it — or, if the classical proof *does* expand divisors somewhere, identify exactly what makes its bookkeeping close where the reconstruction's did not.
3. **The exact statement proved**: weight (`q`, `φ(q)`, `q/φ(q)` — read it, don't recall it), bracket shape, constants, uniformity. Compare against Harper's q-weighted statement and reconcile any difference.
4. **Constant visibility**: track what the proof actually delivers — whether the bracket is exactly `Q(Q+N)`-shaped and what the implied constant's structure is.

If the extracted proof does not resolve items 1–2, the reading is incomplete — re-read; do not paper over.

## Workstream 3. The re-targeting audit (own commit)

**Entry condition: WS2 has produced a complete mathematical extraction as defined above — the full reconstructed inequality chain with all indices, weights, ranges and constants, including every intermediate estimate as the literature states it. If that condition is not met, this workstream does not begin** and the brief closes in the unresolved-extraction outcome below. Do not register any Lean target that merely pretends to represent an argument the extraction has not captured.

Decide, with documented evidence — never for compilability:

1. **The consumption-side weight requirement**: from WS1 item 3, which weight the type-II machinery actually needs. If the downstream consumption only needs a weaker form, record that — but the decision must be evidence-based, not convenience-based.
2. **The target re-fix**: the exact corrected target statement for the coprime large sieve part 1, matching the classical statement as extracted. Register it as a new unproved `Prop` obligation (compile it; no proof), alongside — not replacing — the frozen register. State plainly that the §10.1 target was mis-fixed relative to the literature, with the before/after evidence.
3. **The arrangement plan and honest cost**: the extracted proof mapped onto the project's existing machinery — which pieces are already theorems (variance identity, character sieve, divisor arithmetic L1–L7), which are dead weight under the correct arrangement (say so plainly — sunk cost is not a reason), which glue is missing, and the total cost in lines/workstreams.

## Workstream 4. Freeze (own commits)

1. Notebook Brief-56 section: an extraction, not a proof — the honesty frame in full; nothing distributional proved.
2. Route pointer; README one accurate sentence; INDEX and obligation register updated.
3. If any new `Prop` obligations were compiled: `FINGERPRINT_brief56.txt` for exactly those declarations, axiom-audited, wired into `check.sh`. Otherwise none, with the verification recorded as in T0.
4. Full `check.sh`; report `CHECK_EXIT`.
5. Local tag `brief-56`. Do not push.

## The two honest outcomes

This brief finishes in exactly one of two states, and both are acceptable:

- **Successful extraction**: a literature-grounded replacement obligation registered as a `Prop` (compile it; no proof), the full extraction in §13, and a credible proof plan with honest cost.
- **Unresolved extraction**: a precise account of what remains unclear — which step, in which source, at which point of the argument — with **no new Lean target pretending to represent the missing argument**. An honest gap map is a success state; a fake target is a failure state.

## Constraints

- **No proof of any arrangement step** — this is the hard gate. If a step can only be understood by attempting its proof, that is recorded as a finding and the agent stops.
- The extraction cites exact pages and theorem numbers for every step; no step from memory or secondary summary.
- The re-targeting decision must be justified by the literature and the consumption evidence — adjusting toward the classical statement is legitimate with documentation; adjusting toward compilability is cheating.
- Small green commits. Nothing pushed except Step 0.
- No edit to any fingerprint-pinned declaration.

## Out of scope

- All formalization of the arrangement — that is the next brief, scoped by this one's costing.
- The coprime sieve part 2, the type-II estimate, Vaughan's identity, BV assembly, Siegel–Walfisz.
- The sharp large sieve constant.

## Report

Per workstream: what each source contained with exact references; the extraction's answers to the four reading-guide questions verbatim; **which of the two outcomes the brief closed in, stated first**; in the successful case: the weight decision and its evidence, the re-fixed target statement verbatim, the arrangement plan with the honest cost including which Brief-53/54 machinery is consumed and which is orphaned; in the unresolved case: exactly which step of which source remains unclear and what was ruled out; stalls, access problems, deviations; freeze results.

## Rules (unchanged)

- Do not post anything anywhere. No public claims, no "novel"/"new"/"discovery" wording in committed text.
- Scratch files live only inside the repository at gitignored paths (`tmp/`).
