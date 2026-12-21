# Math Atlas: Brief 51

The character large sieve and transfer audit: dependency graph and exact Lean interface

This is an **audit brief**. No analytic theorem is proved. Brief 50 proved the additive large sieve inequality and answered the capability question. The next unknown is not capability but *route and reach*: how the additive theorem transfers to the character form, what that form needs to become a distribution estimate, and — the decisive question — whether the distribution propositions of Brief 48 (Hypothesis 6.3, both shapes, in the well-factorable form the Chen chain consumes) lie within reach of large-sieve-plus-Siegel–Walfisz methods or require technology of a materially different cost class. The deliverables are a dependency graph and compiled Lean interface statements. **No distribution estimate, no Chen-type claim, no theorem of analytic content is advanced, and every docstring must say so.**

## Step 0. Push the preceding brief

Verify `git status` clean. `git push origin master` (never force) — master carries the eleven Brief-50 commits `0d5bd78…c85d036` and the review-side paper commit `1cad14f` on top; if rejected, stop and report. Then push the `brief-50` tag (it points at `c85d0360b5db072911382e3d33ba2782c93d37b2`) and verify both with `git ls-remote`. For this brief's own tag `brief-51`: create it locally at the end, **do not push** it until the reviewer asks.

## T0. Housekeeping (own commit)

1. Commit `specs/math-atlas-brief-51.md` unchanged.
2. **Documentation correction (comment/prose only, no declaration changes).** `LargeSieveBridge.lean`'s docstring and the Brief-50 notebook section say the canonical obligation implies the amended one "never conversely" / "and not conversely". As a logical claim this is unsubstantiated (if the canonical form is true, the converse holds vacuously). Replace with the accurate statement: the machine-checked direction is canonical ⇒ amended; the converse does **not follow by comparing constants**, since `πN > N`. Verify `check.sh` still passes; the Brief-50 fingerprint covers declarations, not comments, so no fingerprint may change.

## Workstream 1. The transfer audit (own commit)

Produce `docs/sg_character_large_sieve.md` §§1–3. Re-open the literature fresh; never memory. Sources must be opened and cited at the specific statements used.

1. **The exact statement.** The character large sieve in the form the distribution arguments consume: `Σ_{q≤Q} (q/φ(q)) Σ*_{χ mod q} |Σ_n aₙ χ(n)|² ≤ (c₁N + c₂Q²) Σ|aₙ|²`, with `*` over primitive characters. Fix the exact quantifiers, the window form, the weight, and the constants as they follow from the Brief-50 theorem (primary `Q² + 2π⌊N/2⌋` and uniform `πN + Q²`).
2. **The transfer route, decided and justified.** The working hypothesis to test, not assume: the transfer is **direct** for primitive characters, with no duality argument — Gauss-sum expansion of `Σ aₙχ(n)` through the additive sums `S(h/q)`, character orthogonality summed over *all* characters mod `q` (an equality, then restriction to primitive ones), the `q/φ(q)` weight cancelling `φ(q)/q`. Decide whether this holds, or whether a separate duality step is required, and write out the full chain with every hypothesis. Correct §6.2 of `docs/sg_large_sieve.md` if its wording (it says "Cauchy–Schwarz over `h`") is inexact.
3. **The Gauss-sum norm at composite moduli.** Mathlib's `gaussSum_mul_gaussSum_eq_card` is stated for a *field* `R`. Determine by compilation whether `‖τ(χ)‖² = q` for primitive `χ` mod composite `q` is available in any form at the pin (`Mathlib/NumberTheory/DirichletCharacter/GaussSum.lean` has `gaussSum_mulShift_of_isPrimitive`). If absent, cost a derivation from finite Fourier orthogonality — e.g. `Σ_a |gaussSum χ (e.mulShift a)|² = qφ(q)` compared against the primitive-character identity — and state it as the exact missing lemma.
4. **The primitive/imprimitive split.** The conductor reduction from imprimitive characters to primitive ones: what bookkeeping is required, what mathlib's `conductor`/`FactorsThrough`/`primitiveCharacter` provides, and the exact additional lemma interface.
5. **Mathlib inventory, compilation-verified** (the Brief-47 discipline): presence at the pin, with printed signatures, of everything the chain consumes — `DirichletCharacter` orthogonality, `gaussSum` material, conductor machinery, sums over `ZMod q` characters. Anything absent is a costed sub-deliverable, never a surprise.

## Workstream 2. The reach audit (own commit)

`docs/sg_character_large_sieve.md` §§4–5. **This is the brief's center of gravity.**

1. **From the character large sieve to the distribution propositions.** For each of the four distribution-side inputs of Brief 48 (Hypothesis 6.3 in both uniformity shapes, and the other analytic obligations the Chen chain names), trace the literature proof from its large-sieve consumption to the stated proposition: bilinear-form estimates, Vaughan/Heath-Brown-type identities for the von Mangoldt function, Siegel–Walfisz and what *it* needs, the passage from large sieve to maximum-over-`u`, and the well-factorable adaptation.
2. **The level-of-distribution classification.** For each proposition state the **level of distribution** it asserts and classify the tools required: *(i)* within large sieve + Siegel–Walfisz + elementary identities (classical Bombieri–Vinogradov territory, level `1/2`); *(ii)* requiring Kloosterman-fraction, spectral-theoretic (Deshouillers–Iwaniec) or other deep exponential-sum technology; *(iii)* requiring zero-density estimates or other zero-free-region input. Where the literature is ambiguous, say so rather than choosing. **The audit must answer plainly: do Hypothesis 6.3's level and shape lie within class (i)?** If any proposition needs class (ii) or (iii), name the exact theorem and its cost class — this is the program's feasibility finding.
3. **Siegel–Walfisz and ineffectivity.** What Siegel–Walfisz requires at the pin (Siegel's theorem and the ineffective constants, or zero-free regions mathlib lacks), and what its ineffectivity does to the *explicit* thresholds the project has maintained. State the consequence for the project's explicit-constants discipline honestly.
4. **The dependency graph as a formal deliverable.** A table or DAG with, for every node from the additive large sieve to each distribution proposition: the statement, source, status (`proved` / `mathlib` / `missing`), classification from item 2, and cost estimate with its basis (analogy to completed briefs, or literature page count — say which). **No node may remain "unknown"**: unresolved nodes must name exactly what blocks resolution.

## Workstream 3. The exact Lean interface (own commit)

New file(s) under `PsiQ2/Analytic/` or `PsiQ2/SophieGermain/LowerBound/` as the audit decides. Statements only:

1. The character large sieve as a `def … : Prop` in the audit-fixed shape, together with the additive-to-character transfer as an explicit *implication* statement `largeSieveUniform_obligation → characterLargeSieve_obligation` stated but **not proved**.
2. The conductor-reduction lemma interface and the composite-modulus Gauss-sum norm statement, as `Prop` definitions.
3. The bilinear/maximum-form estimate the distribution arguments consume, in verbatim literature shape.
4. Each statement compiles. **No proofs, no `sorry`, no `native_decide`, no new axioms** — `def … : Prop` only, as the project's obligation catalogue does. Every statement's docstring names its source theorem and what discharges it.
5. The canonical `largeSieve_obligation` (`N + Q²`) appears in the register as an **explicit open item** with the Montgomery–Vaughan/Selberg route (Hilbert inequality) recorded as its path — it must not be obscured by the proved relaxed form.

## Workstream 4. The decision document (own commit)

`docs/sg_character_large_sieve.md` §6. Price the options the audit reveals, advocating none: formalizing the character transfer (the cheap, immediate step), the bilinear/BV machinery, the sharp large sieve, or stopping at the large sieve and redirecting — each with cost, dependencies, and the exact point at which a class-(ii)/(iii) wall appears if one does. The decision belongs to the project owner; the document informs it.

## Workstream 5. Freeze (own commits)

1. Notebook Brief-51 section with the strict honesty frame: an audit; nothing proved; the interface statements are obligations, not results.
2. Route pointer; README one accurate sentence.
3. `FINGERPRINT_brief51.txt` covering the new declarations; `AxiomAudit.lean` extended as needed; frozen tracks bit-identical except `AxiomAudit.lean`/`check.sh`/`ARCHITECTURE.md` and the T0 comment-only edits.
4. Full `check.sh`; report `CHECK_EXIT` and piecewise verification.
5. Create the local tag `brief-51`. Do not push it.

## Constraints

- **Hard gate against implementation creep.** No proof of any transfer step, Gauss-sum lemma, conductor lemma, or estimate. Compiled statements and documents only. If a statement can only be fixed by attempting its proof, record that as the finding and stop.
- Literature opened, never recalled; every cited statement carries its source and location.
- Everything at standard axioms; no `sorry`, `native_decide`, new axioms, or soundness-weakening `set_option`s.
- The honesty frame is load-bearing: no docstring or document may present an interface statement as progress on prime distribution.
- Small green commits. Nothing pushed except Step 0.

## Out of scope

- Proving the character large sieve, any distribution estimate, or Siegel–Walfisz.
- Any sharpening of the additive large sieve constant.
- Any change to the Chen map beyond the T0 documentation correction.

## Report

Per workstream: the transfer route decided and its full hypothesis chain; the composite-modulus Gauss-sum finding; the primitive/imprimitive bookkeeping; the mathlib inventory with verdicts; **the level-of-distribution classification — the plain answer to whether the Brief-48 propositions lie within class (i)**; the Siegel–Walfisz/ineffectivity finding and its effect on explicit thresholds; the dependency graph with no unknown nodes; the compiled interface statements; the decision document's pricing; stalls and deviations; freeze results.

## Rules (unchanged)

- Do not post anything anywhere. No public claims, no "novel"/"new"/"discovery" wording in committed text.
- Scratch files live only inside the repository at gitignored paths (`tmp/` is ignored; the root `.lake/scratch` is not — relocate any scratch material there into `tmp/`).
