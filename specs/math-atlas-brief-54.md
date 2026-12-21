# Math Atlas: Brief 54

The divisor arithmetic inputs and the coprime large sieve, part 1

This is a **consumption-driven proof brief**. Brief 53 machine-checked the coprime reduction — the variance identity in exact classical form and the imprimitive expansion with its divisor-weight inequality — and its audit established that what stands between those pieces and the coprime large sieve part 1 is C3 (the divisor-sum arithmetic inputs: `Σ r/φ(r)`, `Σ 1/φ(r)`, `Σ τ²`, and `φ(q₁r) ≥ φ(q₁)φ(r)`) plus C4 (the assembly). This brief proves C3 at exactly the strengths C4 consumes, then assembles the first coprime-sieve theorem. **The objective is one coherent theorem, not a collection of formalised inequalities.** Even when complete, the result is an unconditional inequality about arbitrary coefficient sequences — not a distribution estimate, nothing about primes in arithmetic progressions, Siegel–Walfisz untouched. Every docstring must say so.

## Step 0. Push the preceding brief

Verify `git status` clean. `git push origin master` (never force) — master carries the Brief-53 commits `1e239de…dfbce20` and the review-side paper commit `5371385` on top; if rejected, stop and report. Then push the `brief-53` tag (it points at `dfbce204ec619d8c733a96dfafd068ee7736193d`) and verify both with `git ls-remote`. For this brief's own tag `brief-54`: create it locally at the end, **do not push** it until the reviewer asks.

## T0. Housekeeping (own commit)

Commit `specs/math-atlas-brief-54.md` unchanged.

## Workstream 1. The consumption audit (own commit — before any proof Lean)

Append §10 to `docs/sg_character_large_sieve.md`. **This workstream is the brief's center of gravity and happens in this order:**

1. **The exact C4 target expression, fixed first.** Write down, before anything else, the complete Lean-shaped statement of the coprime large sieve part 1 that this brief will prove: the exact left side (sum over `q ≤ Q`, over coprime classes, of the squared deviation from the coprime mean — matching `variance_identity_coprime_classes`'s output shape exactly), the exact bracket on the right (the literature's `Q(Q+N)` shape with the character sieve's actual constants propagated through — the project has `πN + Q²` and `Q² + 2π⌊N/2⌋`, not the sharp form), every constant explicit, every edge case (`Q = 1`, empty windows) decided. This statement is the brief's fixed target; nothing is proved that does not serve it.
2. **The backward derivation: a consumption table.** From the assembly chain fixed in the Brief-53 audit (variance identity → conductor regrouping → imprimitive expansion with divisor weights → rearrangement → absorption), derive backwards exactly which divisor estimates at which strengths are consumed at each named step: a table with rows = consumption sites, columns = the exact estimate needed there (statement, uniformity, constants). **No lemma is proved in WS2 that is not a row of this table.** Where the same estimate is needed at multiple strengths, the table says which is the binding one.
3. **The reuse inventory, itemized.** Three inspections, each with verdicts: **(i)** mathlib's `ArithmeticFunction` and totient API at the pin — what exists for `φ`, `τ`, `μ`, divisor convolutions, and what the exact gap list is; **(ii)** the project's own machinery — the Briefs 39–42 Selberg-denominator divisor-sum work (the `Σ6^{ω(d)}` telescoping induction, the cop6 chain decompositions, exact-factor techniques) and the Brief-45/47 prime-reciprocal and Euler-product inputs — for each piece, whether it transfers, adapts, or is structurally irrelevant; **(iii)** whether each required estimate can be derived from multiplicative identities already machine-checked anywhere in the project. **The safeguard is explicit**: the Brun/Mertens results bound sums of a different arithmetic structure (prime reciprocals, `6^{ω(d)}` over squarefree kernels, coprime-to-6 chains); the C3 sums (`Σ r/φ(r)`, `Σ 1/φ(r)`, `Σ τ²`) have different structure, and transfer must be demonstrated per-estimate, never assumed. Record also the cheap direct shapes where they exist (e.g. `r/φ(r) = Σ_{d|r} μ²(d)/φ(d)` and the Euler-product majorization) and whether the project already has the pieces for them.
4. **The re-estimate, honest.** After items 1–3: the revised cost of C3 at the consumption-table strengths, and a plain verdict on whether C3+C4 is one brief. If not, say so and re-scope — that is a finding, reported, not worked around.

## Workstream 2. The arithmetic inputs (own commits)

Prove each row of the consumption table as a standalone theorem, in dependency order, each with its consumption site named in the docstring. Expected content per the Brief-53 audit — the consumption table governs, not this list:

1. `φ(q₁r) ≥ φ(q₁)φ(r)` (L3 — small).
2. `Σ_{r≤R} r/φ(r)` and `Σ_{r≤R} 1/φ(r)` at the exact constants the table fixes (L1/L2).
3. `Σ_{m≤N} τ(m)²` at the table's exact strength (L4).

Everything unconditional elementary divisor-sum manipulation; constants explicit; no analytic input. **If any row cannot be established at the table's required strength using the audited machinery, stop: record exactly which row, at which strength, and what blocked it — and do not start WS3.**

## Workstream 3. The assembly (own commits — gated on WS2 complete)

**Entry condition: every row of the consumption table is a proved theorem at the required strength. If that condition is not met, this workstream does not begin.**

1. The divisor bookkeeping of the assembly: Cauchy–Schwarz over divisor sums, the rearrangement over `q = dk`, the absorption of the divisor weights by L1–L4 — each step named.
2. **The coprime large sieve, part 1** — the WS1 target statement exactly as fixed, as a standalone theorem `coprime_large_sieve_part1` (or the audited name), consuming `variance_identity_coprime_classes`, `conductorReorganization_holds`, `norm_sq_characterSum_changeLevel_le`, and the character large sieve of Brief 52. Unconditional.

## Workstream 4. Freeze (own commits)

1. Notebook Brief-54 section with the strict honesty frame: the coprime large sieve part 1 (if reached) is an inequality about arbitrary coefficient sequences with no arithmetic content beyond characters and divisor arithmetic; it is **not** a distribution estimate; part 2 and the type-II estimate remain open; Siegel–Walfisz untouched. If the fracture was taken, the notebook states exactly what was proved and the exact remaining gap.
2. Route pointer; README one accurate sentence; the obligation register updated.
3. `FINGERPRINT_brief54.txt` for all new declarations; `AxiomAudit.lean` extended; frozen tracks bit-identical except spec-permitted `AxiomAudit.lean`/`check.sh`/`ARCHITECTURE.md`.
4. Full `check.sh`; report `CHECK_EXIT` and piecewise verification.
5. Local tag `brief-54`. Do not push.

## Constraints

- Everything at standard axioms; no `sorry`, `native_decide`, new axioms, or soundness-weakening `set_option`s.
- **Consumption-driven, not lemma-driven**: no theorem is proved that the consumption table does not consume.
- Every constant explicit; no unspecified `≪` in any theorem.
- **The fracture is the WS2/WS3 boundary, exactly as stated**: incomplete or under-strength C3 means no assembly is attempted, and the deliverable is the audit, the proved rows, and the exact remaining gap — a coherent state, not a forced one.
- No edit to any fingerprint-pinned declaration.
- The character sieve is consumed as a black box at the proved constants; the sharp `N + Q²` obligation is not approached.
- Small green commits. Nothing pushed except Step 0.

## Out of scope

- The coprime sieve part 2 (the equidistribution-hypothesis version) and the type-II estimate (Proposition 7.4) — Brief 55.
- Vaughan's identity, the BV assembly, the well-factorable gluing — Brief 56, conditional on the equidistribution hypothesis throughout.
- Siegel–Walfisz and everything analytic downstream of it.
- The sharp large sieve constant.

## Report

Per workstream: the fixed C4 target statement verbatim; the consumption table and whether anything was proved outside it; the reuse inventory verdicts itemized, including what the Brun/Mertens machinery did and did not provide; the re-estimate and whether the brief stayed one brief; which rows of the table were proved and at what exact constants; whether the assembly was entered and closed; if the fracture was taken, exactly which row blocked at which strength; stalls and deviations; freeze and audit results.

## Rules (unchanged)

- Do not post anything anywhere. No public claims, no "novel"/"new"/"discovery" wording in committed text.
- Scratch files live only inside the repository at gitignored paths (`tmp/`).
