# Math Atlas: Brief 47

Explicit Mertens refinement and Brun exponent recovery

This brief improves Brief 45's unconditional endpoint by replacing its crudest input. The machine proved `sgSurvivorCount x (z x) ≥ c·x·(log log x)^16/(log x)^16`; the exponent 16 is forced entirely by the constant 8 in the explicit prime-reciprocal input `primeReciprocalSum_le_eight_log_log_add_twenty`. This brief establishes the correct-order explicit bound `Σ_{p≤z} 1/p ≤ log log z + C` with an explicit, rigorously justified constant `C` and an explicit range, propagates it through the Euler product, and rebuilds the endpoint toward its classical shape `c·x·(log log x)²/(log x)²`. Brief 45's theorems remain untouched throughout.

## Step 0. Push Brief 46 (do this first, own step, no code changes)

Brief 46 is complete and reviewed, but `master` is 7 commits ahead of `origin` and the tag `brief-46` exists only locally.

1. Check `git status` is clean, and `git log --oneline origin/master..master` lists exactly the seven Brief 46 commits (`0041836` … `4fa8fc1`).
2. `git push origin master` (a normal push; never force).
3. `git push origin brief-46` (the tag, pointing at `4fa8fc17f98366492581a72a48998fedf1a8bde4`).
4. Verify with `git ls-remote origin refs/heads/master refs/tags/brief-46`. Report both hashes. If any push is rejected, stop and report.

For this brief's own tag `brief-47`: create it locally at the end, **do not push** it until the reviewer asks.

## T0. Housekeeping (own commit)

Commit `specs/math-atlas-brief-47.md` unchanged.

## Workstream 1. Isolate the Mertens result (own commit)

**Design before Lean.** Produce `docs/sg_mertens_refinement.md` containing, before any formalization:

1. **The exact target statement.** Read the consumption site first: exactly what shape `BrunMainTerm.lean`'s product lower bound (`sgEulerProduct_ge_exp_neg` and its dependencies) requires of the prime-reciprocal input — the precise quantifier structure, the precise sum, the precise type coercions. The target is the exact inequality the machine consumes, not a broader theorem whose interfaces happen to be close. Record both the existing input's exact statement and the target's, side by side.
2. **The derivation chain, written out in full on paper.** The intended elementary route: (a) `log(n!) = n·log n − n + O(log n)` with explicit error, by elementary comparison — no Stirling machinery; (b) Legendre's formula for `v_p(n!)` and the expansion of `log(n!)` over primes, giving `Σ_{p≤x} (log p)/p = log x + O(1)` **at leading constant exactly 1** — this is the load-bearing step, and it must not route through `π(x)`: partial summation directly on `π` caps the constant at the Chebyshev constant (`log 4` or worse) and defeats the entire purpose; (c) explicit partial summation — preferably in discrete form over integers, avoiding measure-theoretic integrals entirely — converting the `(log p)/p` estimate into `Σ_{p≤x} 1/p ≤ log log x + C` for `x` in an explicit range, with every error term carried explicitly. Each step in the document: exact statement, exact proof sketch, exact source of every constant.
3. **The reuse audit.** What already exists, compilation-verified at the pinned mathlib, never from memory: Legendre's formula or factorial-factorization API; central binomial coefficient infrastructure; the project's own explicit `π(x) ≤ 8x/log x` — and the key observation: it yields `θ(x) = Σ_{p≤x} log p ≤ 8x` essentially for free, and a Chebyshev-type bound is needed **only inside error terms**, where any constant serves, since the leading constant 1 comes exact from the `log(n!)` main term. Verify this decomposition claim on paper before building on it; if it is wrong, the design changes and the document says so.
4. **The reference inspection.** The Brief-46 audit recorded that the vendored `IEANTN/Mertens.lean` in the external LeanPool project contains explicit-constant-witness Mertens forms by Goldmakher's elementary method. Re-clone that repository read-only into gitignored scratch (no build needed — reading only) and inspect the declarations **as mathematical references**: which chain they use, where the constants come from, what `EulerMaclaurin`/`Architect` provide. Record what was learned as mathematical facts. Nothing is copied; the provenance and licensing facts of Brief 46 apply unchanged; the dependency is never imported, even experimentally.
5. **The fallback, stated in advance.** If the explicit elementary chain stalls irrecoverably, the documented fallback is the qualitative-PNT route (`Nat.isEquivalent_primeCounting` + Abel summation, non-effective constants, existential-only witnesses) — a weaker outcome preserving the exponent recovery but losing explicitness. Taking the fallback is a reportable deviation, never silent.

Checkpoint: the document is complete, the chain is written down with every constant sourced, the consumption site is quoted exactly. Only then Lean.

## Workstream 2. Formalise the improved input (own commits)

Build the chain in the project's own library, in small green commits, in the locations the reuse audit identifies (new files under `lean/PsiQ2/` following existing structure; do not restructure existing files). Requirements:

1. Every step exact and explicit: no `o(1)`, no filters-atTop reasoning in the input chain — the output is an explicit inequality `Σ_{p≤z} 1/p ≤ log log z + C` valid for an explicit range `z ≥ z₀`, with `C` and `z₀` specific closed-form or computed numerals. (The value of `C` is whatever the chain delivers — no optimization; crude is fine. The constant **on the `log log` term must be exactly 1** — that is the entire point.)
2. The final theorem's statement shape mirrors the consumption site so the integration is a substitution, not an adaptation layer.
3. No `sorry`, no `native_decide`, no new axioms, no weakening `set_option`s, as always. Numerics may guide but never prove.
4. If a step cannot be completed as designed, stop, document, and report — do not silently weaken the constant-1 requirement.

## Workstream 3. Recover the product exponent (own commit)

Propagate through `V(z) = (1/2)·∏_{3≤p≤z} (1 − 2/p)`:

1. The new product lower bound, dimension 2: `V(z) ≥ c/(log z)²`-shape — i.e. exponent **exactly 2** — for `z` in an explicit range, with `c` explicit. Watch the correction terms: `log(1 − 2/p) ≥ −2/p − κ/p²`-type inequalities with the summable `Σ 1/p²` tail bounded explicitly, as the existing analysis already does — reuse that machinery verbatim where possible.
2. If exponent exactly 2 cannot be reached, establish precisely what prevents it — a named missing inequality, a specific constant that does not close — and document it. Do not ship a silently larger exponent.

## Workstream 4. Rebuild the endpoint (own commits)

1. Adapt the assembly: the tail analysis, truncation level, sieve level, and remainder constraints re-verified under the stronger input. The expectation is loosening, not tightening — the new input is strictly stronger, so constraints should gain slack — but every constant must actually be re-derived, not assumed to carry over. The sieve level `z(x) = ⌊exp(log x/(320·log log x))⌋` and truncation structure may be kept unchanged if the constraints still close at them; no re-optimization is wanted.
2. **The acceptance criterion is a demonstrably improved unconditional theorem**, not merely a stronger Mertens lemma: a new endpoint theorem of the shape `∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℕ, ∀ x ≥ x₀, sgSurvivorCount x (sgBrunSieveLevel x) ≥ c·x·(log log x)²/(log x)²`, unconditional, machine-checked, with the sieve level explicit in the statement as before. If the exact exponent 2 shape is unreachable for a documented reason, the shipped theorem is whatever the machine actually delivers, documented as such — but the reason must be named.
3. The omega corollary: re-derive whatever survives naturally; no heroics.

## Workstream 5. Freeze and audit (own commits)

1. **Brief 45's theorems are preserved exactly**: `sg_brun_lower_bound`, `sg_brun_omega_corollary`, `sg_brun_omega_unbounded` and every Brief-45 declaration keep their exact statements — the new endpoint is a new, clearly named theorem (e.g. `sg_brun_lower_bound_exp_two`), with documentation explaining what each variant is. Nothing is silently changed.
2. Update `docs/sg_mertens_refinement.md` to its final state (the design document becomes the technical record); notebook Brief-47 section with the explicit-constant framing and the no-piSG/no-almost-prime honesty carried over; README status block; route document dated pointer note only.
3. `FINGERPRINT_brief47.txt` covering all new declarations, wired into `check.sh`; `AxiomAudit.lean` extended; closures updated if required. Scan extensions if new directory depth requires them.
4. Run the full `check.sh` at the final state and report `CHECK_EXIT`, plus the piecewise verification: fingerprint counts, closure lines, axiom-audit totals with zero nonstandard entries — including both the old and new endpoint theorems.
5. Frozen-track audit: `git diff brief-46 HEAD --name-only` — the only `.lean` changes outside new files must be `AxiomAudit.lean` and `check.sh`; report the diffstat.
6. Create the local tag `brief-47` at the final commit. Do not push it.

## Constraints

- No copying of external code, in any workstream — reference reading only. No use of the external project as a dependency, even experimentally.
- The leading constant on the `log log` term must be exactly 1 in the new input; a proof of `≤ K·log log z + C` for any `K > 1` is not the target and does not satisfy Workstream 2 — such an outcome is a documented partial result, not the theorem.
- No little-o machinery in the input chain; explicit inequalities throughout. (If the fallback of Workstream 1 item 5 is ever taken, this constraint relaxes exactly there, and the deviation is reported.)
- Citation discipline as before: anything load-bearing opened and read; the external repository referenced only as mathematics read, never as code reused.
- Small green commits. Nothing pushed except Step 0.

## Out of scope

- Any piSG lower bound, prime content, or almost-prime claim — the endpoint remains a survivor-count theorem, documented as such.
- Optimization of constants beyond what the chain naturally delivers (`C`, `z₀`, `320`, the truncation constants all stay crude).
- The linear sieve, the tier-2 program, and any external-project use beyond the WS1 reference reading.

## Report

Per workstream: the exact target statement as consumed and as proved; the constants `C`, `z₀` delivered; where each came from; the propagation chain; the final endpoint statement exactly as machine-checked; all stalls and deviations; the freeze and audit results.

## Rules (unchanged)

- Do not post anything anywhere. No public claims, no "novel"/"new"/"discovery" wording in committed text.
- Scratch files live only inside the repository at gitignored paths.
- If a workstream item cannot be completed as specified, stop at that item, document the exact obstruction, and finish what the spec permits. Do not improvise a weaker substitute silently.
