# Math Atlas: Brief 44

From sieve survivors to almost-primes: a research and architecture brief for the lower-bound direction

This is **not a theorem-proving brief**. It is a research and architecture brief. Its deliverable is a document answering one question — *what is the shortest mathematically credible route from the existing Sophie Germain infrastructure to a Chen-type almost-prime theorem?* — together with a small, honest Lean foundation for whatever that route needs first. No lower-bound theorem is proved in this brief, and none is promised.

## Step 0. Push Brief 43 (do this first, own step, no code changes)

Brief 43 is complete and reviewed, but `master` is 9 commits ahead of `origin` and the tag `brief-43` exists only locally.

1. Check `git status` is clean, and `git log --oneline origin/master..master` lists exactly the nine Brief 43 commits (`928d01f` … `47ef825`).
2. `git push origin master` (a normal push; never force).
3. `git push origin brief-43` (the tag, pointing at `47ef825285797476412a0d0bb2e745d4d7572fbf`).
4. Verify with `git ls-remote origin refs/heads/master refs/tags/brief-43` that the remote matches. Report both hashes. If any push is rejected, stop and report. Do not rebase, amend or force anything.

For this brief's own tag `brief-44`: create it locally at the end, **do not push** it until the reviewer asks.

## T0. Housekeeping (own commit)

Commit `specs/math-atlas-brief-44.md` unchanged.

## Workstream 1. The mathematical target, against the literature (own commit)

Distinguish three increasingly difficult results, stated exactly:

1. **Positive sifted count.** A lower bound, growing with `x`, for the number of `n ≤ x` surviving a suitable collection of sieving conditions on `n` and `2n + 1`.
2. **Almost-prime infinitude.** Infinitely many primes `p` for which `2p + 1` has at most two prime factors, counted with multiplicity (`P₂`).
3. **Sophie Germain infinitude.** Infinitely many `p` with both `p` and `2p + 1` prime — the original open problem.

Produce a tier table for the route document. For each tier: exact statement, mathematical status (open / theorem with citation), and what a Lean formalization of it would contribute.

**The central literature question is tier 2.** A Chen-type theorem for linear forms on the primes — infinitely many primes `p` with `2p + 1` a `P₂` — is reported in secondary sources as known. Verify or refute this properly:

- Find the primary or standard-monograph citation. Candidates to check: Halberstam–Richert, *Sieve Methods* (weighted-sieve chapter); Richert, *Selberg's sieve with weights* (1969); Chen's 1973 paper (Theorem II is the twin-prime instance); Nathanson, *Additive Number Theory: The Classical Bases* (GTM 164, chapters 9–10, the self-contained proof of the Goldbach instance); Matomäki–Shao (2017) for the "weighted Chen theorem for admissible pairs". Give theorem numbers and pages.
- State the exact theorem as published for the pair `(p, 2p+1)` or the general admissible-pair instance it falls under: the factor-count bound, any lower bound on the size of the prime factors (the literature reports a scale like `p^{1/10}`), and the weighting level used.
- Check for explicit (effective/uniform) versions: Johnston–Bordignon–Starichkova (arXiv 2207.09452) and the related explicit-Chen literature. An explicit version would matter to this project even though infinitude results need none.
- Check what is known beyond `P₂` for these forms (recent `P₃`/`P₄`-type results with roughness conditions), and what their proofs additionally assume.

**Source rules.** A result counts as "known" only with a citation to a peer-reviewed paper or an established monograph, with theorem number and page. Preprints that are unreviewed, or that declare themselves AI-generated or AI-reviewed without human peer review, may be mentioned in the survey but must be flagged as such and **cannot carry the weight of a "known theorem" claim**. Web encyclopaedia entries may orient but never count as citations. Every citation in the final document must have been opened and read at the relevant theorem, not copied from another survey.

## Workstream 2. Reuse audit of the existing project (own commit)

A formal inventory of what the upper-bound project contributes to the lower-bound direction. For each component: what it is, whether it transfers, and **why or why not** — the direction of the inequalities matters, and the audit must not assume transfer. Answer each of these questions explicitly:

1. Local admissibility calculations and the exact local factors at 2 and 3 — do the same local densities `g(q)` appear in the linear sieve for the sequence `{2p + 1 : p prime}`, and in what form?
2. The coprime-to-6 and arithmetic-progression estimates — is anything here an ingredient of a lower-bound sieve, or is it all specific to upper-bound remainder control?
3. The radical-block decomposition and the family bound — these are lower bounds for a *denominator* in an upper-bound sieve. State plainly whether a Selberg-sieve denominator lower bound has any use in a lower-bound sieve argument. If the honest answer is none, say none.
4. The explicit denominator bounds and covers — the project invested heavily in explicit constants. State plainly what explicit constants are worth for an asymptotic infinitude result, where big-O suffices. Do not manufacture reuse that does not exist.
5. The arithmetic-function infrastructure (`ω`, `Ω`, `τ`, `rad`, multiplicativity lemmas, squarefree divisor sums) — the likely genuine reuse. List the specific proved lemmas a weighted-sieve formalization would need.
6. The finite combinatorial verification capability and the engineering (`check.sh`, fingerprints, closure, axiom audits) — what transfers directly.
7. The conditional-hypothesis pattern: `SGDyadic` in `ConditionalDensity.lean` is a named `Prop` definition with every use explicit in `Conditional*` files. This is the project's existing mechanism for black-boxing an unproved analytic input. Confirm it is the right pattern for the inputs the route will need (Bombieri–Vinogradov, the linear sieve bounds), or say what is wrong with it.
8. The existing definitions `IsAlmostPrime` (in `AlmostPrime.lean`, `Ω`-count with multiplicity — matching the literature's `P_r`) and `sgSurvivor`/`sgSurvivorCount`. Do they match what the literature skeleton needs, or must they be generalized? State exactly what is reusable as-is.

## Workstream 3. The parity barrier and the exact missing input (own commit)

This is the core of the brief. Using Nathanson GTM 164 chapters 9–10 as the self-contained anchor and Halberstam–Richert as the classical reference, reconstruct the dependency skeleton of a Chen-type proof **for the specific forms `n` and `2n + 1`** — not for twin primes or Goldbach in the abstract. The output is a dependency graph in which every node is annotated with: what it is, what it depends on, and its formalization status.

1. **The node list, at minimum:**
   - the linear sieve upper and lower bounds for dimension `κ = 1` (Jurkat–Richert or Rosser–Iwaniec), including the sieve functions `F(s)`, `f(s)` and their differential–delay equations, and the remainder-level hypothesis;
   - the Bombieri–Vinogradov theorem — the Type I distribution input at level `1/2`;
   - the Siegel–Walfisz theorem, insofar as the chosen route needs it for small moduli;
   - the large sieve inequality, and whichever mean-value or zero-density input the chosen proof of Bombieri–Vinogradov actually uses — follow the real dependency chain of one specific proof, not a generic description;
   - Chen's weighting device: the weights, the exponent choices (e.g. `z`, `y` in Nathanson's notation), the decomposition into sifted sums, and the numerology that makes the weighted count positive at level `1/2`;
   - the switching/role-reversal treatment of the triple-product sum, and the bilinear form inequality (Nathanson §10.7) — determine **precisely** whether the `2p + 1` instance needs it, or whether Bombieri–Vinogradov suffices for that piece, and say why;
   - the singular series and local density factors for these forms.
2. **The parity barrier, written properly.** Explain with the standard argument why sieve machinery with only Type I information cannot distinguish primes from products of two primes — why no upper-or-lower sieve of the present kind can ever prove tier 3 — and identify exactly which step of Chen's argument escapes the barrier and at what cost (the weighted count includes but cannot isolate primes). This section is the answer to "where the existing mathematics stops being sufficient", and it should be written carefully enough that a non-sieve-specialist can follow it.
3. **The transfer analysis.** For the sequence `{2p + 1 : p prime ≤ x}` sifted over odd primes: write the density function `g(q)`, confirm the sieve dimension is 1, identify every way in which the instance differs from the twin instance `p + 2` (the prime 2 never divides `2n + 1`; the singular series constants differ), and check that no step of the proof fails to transfer. If the published literature already does exactly this instance, cite it and use its account; if it must be reconstructed by transfer, flag every step that needed checking.
4. **Formalization status per node, across systems.** For each node: is it in this project (no — verify), in mathlib (test by actual import in a scratch file, never by memory — check at least: the Selberg sieve framework's exact scope, Dirichlet characters and `L`-functions, the large sieve, Bombieri–Vinogradov, Siegel–Walfisz, the prime number theorem and Wiener–Ikehara, Jurkat–Richert-type sieve lower bounds, Brun-type lower sieves), in the PrimeNumberTheoremAnd project or another Lean library (inspect the repositories), or in another proof assistant (Isabelle's prime number theorem, anything else found)? Annotate with the exact module or repository path where it exists.
5. **The exact missing input list.** The output the brief exists for: a list of the mathematical inputs that are missing from everything currently formalized, ordered by the dependency graph, each with an honest effort estimate calibrated against known formalization landmarks (e.g. the effort the prime number theorem took). If the conclusion is that the shortest credible route passes through a full formalization of Bombieri–Vinogradov and that this is a landmark-scale effort, the document must say exactly that, without softening.
6. **Tier costing.** Cost the three Workstream-1 tiers separately. In particular check the reviewer-supplied hypothesis, and confirm or refute it: tier 1 over integers (positive survivor counts) needs only a Brun-type lower-bound sieve with trivial arithmetic-progression distribution — no Bombieri–Vinogradov — and is therefore in a completely different cost class from tier 2. If true, the proposed brief sequence should reflect it.

## Workstream 4. The Lean research foundation (gated; own commit)

**Hard gate.** Do not start this workstream until the Workstream 1–3 boundary map is written. Every definition and statement in this directory must cite the route document section it implements. If the audit's conclusions change the shapes needed, the audit wins.

Create `lean/PsiQ2/SophieGermain/LowerBound/` containing, as a start:

1. Definitions of the sifted sequences and sifted-sum notation matching the literature skeleton (as `Finset`-based definitions, consistent with the project's existing style).
2. The almost-prime predicates — reuse `IsAlmostPrime` if the Workstream 2 audit says it fits; otherwise generalize under new names, never editing the existing statements.
3. The local admissibility and density facts for these forms, as far as they are elementary.
4. **The finite combinatorial identities of the weighting argument, proved in full.** The core weighting inequality relating the count of primes `p` with `2p + 1` a `P₂` to the sifted sums is finite combinatorics and can be proved completely, with no analytic input. This is the most valuable Lean deliverable of the brief: it isolates, in machine-checked form, exactly where the analytic inputs enter. State and prove whatever finite identities the Workstream 3 skeleton requires.
5. The black-boxed analytic inputs as named `Prop` definitions in the project's conditional style (the `SGDyadic` pattern): explicit, named, and confined to files whose names begin with `Conditional`. If any conditional theorem chaining the finite identities to the black-box inputs is within reach without new analytic machinery, state and prove it; do not force it.
6. A module docstring in the directory's first file explaining what is proved, what is assumed, and what is missing, matching the route document.

**Hard constraints for the new directory:**

- `check.sh`'s forbidden-artifact scan currently covers `PsiQ2/*.lean` and `PsiQ2/*/*.lean` — one level deep. The new directory is two levels deep and would escape the scan. Extend the scan (e.g. add `PsiQ2/*/*/*.lean`) in the same commit that adds the directory, and confirm the scan actually runs on the new files (test it).
- No `sorry`, no `native_decide`, no `set_option` hacks, no `axiom` declarations anywhere — black-boxed inputs are `def … : Prop` hypotheses only. No new axioms of any kind; the axiom audit must still print only `[propext, Classical.choice, Quot.sound]` for every project declaration.
- No changes to any existing `.lean` file outside the new directory, except: extending `AxiomAudit.lean` with the new declarations, extending `check.sh`'s scan depth, and adding the new module to `lean/PsiQ2.lean`'s import list if the project convention requires it. Nothing else.
- No new `piSG` endpoints, so the closure script's endpoint list is unchanged.

## Workstream 5. The route document, documentation, and freeze (own commits)

1. Write `docs/sg_lower_bound_route.md`. It answers one question: **what is the shortest mathematically credible route from the existing Sophie Germain infrastructure to a Chen-type almost-prime theorem?** Required contents:
   - the literature-backed assessment of the target (Workstream 1, with citations);
   - the dependency graph of the required mathematics, annotated with formalization status (Workstream 3);
   - the reuse assessment of the existing Lean results, including the honest negatives (Workstream 2);
   - the list of missing analytic estimates, ordered and costed (Workstream 3);
   - the tier costing and a proposed sequence of formalization briefs, each with scope and stop rules;
   - a final section stating plainly where the mathematics stops being sufficient, and what the total effort scale is. No softening.
2. Update `docs/sophie_germain_notebook.md` with a short section recording that Brief 44 was a research/architecture brief, what the route document concluded in one paragraph, and that no lower-bound theorem was proved.
3. Update the README status block to `brief-44` with one sentence describing the brief's nature; do not add claims of lower bounds anywhere in the README.
4. Freeze: `lean/PsiQ2/FINGERPRINT_brief44.txt` covering the new declarations, wired into `check.sh`; all previous baselines must pass unchanged. Run the full `check.sh` at the final state; report `CHECK_EXIT`.
5. Audit: `#check` the new statements against the intended forms; `#print axioms` for every new declaration in `AxiomAudit.lean`; confirm the frozen upper-bound track is untouched (`git diff brief-43 HEAD` restricted to `lean/PsiQ2/SophieGermain` shows nothing outside `LowerBound/`); secrets scan; working tree clean; nothing pushed.
6. Create the local tag `brief-44` at the final commit. Do not push it.

## Constraints (unchanged where they apply)

- No changes to the frozen upper-bound theorems; no weakening or silent modification of any existing theorem statement.
- No introducing axioms to make a proposed lower-bound argument compile. No `sorry` anywhere, including scaffolding.
- No claiming a Chen-type result until its hypotheses have been checked against these exact linear forms, and no presenting the transfer as verified without the Workstream 3 analysis.
- No numerical experiment presented as evidence of infinitude. This brief is expected to be essentially numerics-free.
- No sources that fail the Workstream 1 source rules carrying the weight of a "known theorem" claim.
- Small green commits, one workstream item at a time. The library must build at every commit.
- Nothing is pushed except as instructed in Step 0.

## Out of scope

- Proving or attempting any analytic input (Bombieri–Vinogradov, the linear sieve bounds, Siegel–Walfisz). Identifying and specifying them is the deliverable; proving them is future briefs.
- Any change to the paper.
- Any new upper-bound constant work.
- Numerical experiments beyond what verifying the literature requires.

## Report

Report per workstream, in the style of previous briefs: what was done, commit hashes, the honest answers to the Workstream 2 audit questions, the exact missing-input list with effort estimates, what the Lean foundation contains and which route-document section each piece implements, all stalls and deviations, and the freeze/audit results.

## Rules (unchanged)

- Do not post anything anywhere. No public claims, no "novel"/"new"/"discovery" wording in committed text.
- Scratch files live only inside the repository at gitignored paths.
- If a workstream item cannot be completed as specified, stop at that item, document the exact obstruction, and finish what the spec permits. Do not improvise a weaker substitute silently.
