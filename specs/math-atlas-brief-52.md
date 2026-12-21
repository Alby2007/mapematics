# Math Atlas: Brief 52

The character large sieve: the additive-to-character transfer, proved

This is a **proof brief, small by design**. Brief 50 proved the additive large sieve; Brief 51 audited the passage to the character form and fixed it as a *direct* route for primitive characters — Gauss-sum expansion, enlargement to all characters, orthogonality, verbatim application of the additive theorem — and registered the exact statements as unproved obligations. This brief turns two of those obligations into theorems and proves one piece of bookkeeping that the next brief consumes. Everything is exact finite algebra over objects mathlib already has. **No distribution estimate is touched, nothing about primes in arithmetic progressions is proved, and Siegel–Walfisz is not approached. The character large sieve is an inequality about finite character sums; every docstring must say so.**

## Step 0. Push the preceding brief

Verify `git status` clean. `git push origin master` (never force) — master carries the Brief-51 commits `122fc06…ea9dd1f` and the review-side paper commit `485abb2` on top; if rejected, stop and report. Then push the `brief-51` tag (it points at `ea9dd1f4792a11331330c1815f57b0f0dbc227eb`) and verify both with `git ls-remote`. For this brief's own tag `brief-52`: create it locally at the end, **do not push** it until the reviewer asks.

## T0. Housekeeping (own commit)

Commit `specs/math-atlas-brief-52.md` unchanged.

## Workstream 1. The construction plan (own commit — short, before any proof Lean)

Append §7 to `docs/sg_character_large_sieve.md`. Four decisions fixed before proof work:

1. **The targets are frozen and must be proved exactly as stated.** `characterLargeSieve_obligation` and `additiveToCharacterTransfer_obligation` (and `conductorReorganization_obligation`, WS4) are pinned by `FINGERPRINT_brief51.txt`, which `check.sh` re-verifies. **They may not be edited.** Theorems are added alongside (`characterLargeSieve_holds : characterLargeSieve_obligation`, and so on). Check by compilation, before anything else, that each frozen statement is *well-formed and true as written* — in particular the `Finset.univ` over `DirichletCharacter ℂ q` and its `Fintype` instance for variable `q` (mathlib's instance is only `Finite`; identify which instance the statement elaborated with, and note `Fintype` is a subsingleton so `univ` is unambiguous), the `q = 1` and small-`N` edge cases, and `Nat.totient` weights. If a frozen statement is unprovable as written, **stop and report** — the remedy is an amendment by addition (the Brief-50 precedent), decided with the reviewer, never an in-place edit.
2. **The Gauss-norm route.** Brief 51 found that mathlib has `DirichletCharacter.norm_gaussSum_stdAddChar : IsPrimitive χ → ‖gaussSum χ stdAddChar‖ = √N` at arbitrary composite modulus, proved through the completed L-function's functional equation, and costed an elementary finite-Fourier derivation (150–300 lines) as the alternative. Decide by measurement, not taste: compile the import, record the build-time and dependency-closure cost to this project's modules, and confirm the statement applies verbatim (`ZMod.stdAddChar`, `ZMod q`, `ℂ`, `NeZero q`). **Default: use mathlib's theorem.** Write the elementary derivation only if the import is demonstrably unacceptable (document why); both routes end at standard axioms, so the choice is architectural, not logical.
3. **The additive-character bridge, stated exactly.** The Brief-50 theorem's phase is `Complex.exp (↑(2 * π * h * n / q) * I)` with `h n : ℕ`; mathlib's Gauss sums use `ZMod.stdAddChar` on `ZMod q`. State the exact bridging lemma (value of `stdAddChar (h * n : ZMod q)` against the real exponential, including the `ZMod.val` cast direction) and the passage between the sum over `h ∈ range q` coprime and the sum over units of `ZMod q`.
4. **The full chain, written once with every hypothesis**: for primitive `χ` mod `q` and every `n` (including `gcd(n,q) > 1`, where both sides vanish): `χ(n) τ(χ̄) = Σ_h χ̄(h) e(hn/q)`, hence `q‖T(χ)‖² = ‖Σ_h χ̄(h) S(h/q)‖²`; orthogonality over *all* characters mod `q` gives `φ(q) Σ_{(h,q)=1} ‖S(h/q)‖²`; enlargement discards imprimitive terms (nonnegative); the weight `q/φ(q)` cancels; sum over `q ≤ Q`; apply Brief 50. No duality and no Cauchy–Schwarz appears anywhere — if the chain as written needs either, the audit was wrong and that is the finding.

## Workstream 2. The finite algebra (own commits)

New file(s) under `PsiQ2/Analytic/` (track-independent) or beside the obligations, the audit's choice documented:

1. **The additive-character bridge** of WS1 item 3.
2. **The primitive expansion.** For primitive `χ` mod `q` and every `n : ℕ`: `χ(n) · gaussSum χ⁻¹ stdAddChar = Σ_{h : ZMod q} χ⁻¹(h) · stdAddChar(h n)` — from `gaussSum_mulShift_of_isPrimitive` applied to `χ⁻¹` (primitivity of the inverse character must be shown or located). Then the norm identity `q · ‖T(χ)‖² = ‖Σ_h χ̄(h) S(h/q)‖²` using the Gauss norm of WS1 item 2 for `χ⁻¹`.
3. **Orthogonality.** `Σ_{χ mod q} ‖Σ_h χ̄(h) S_h‖² = φ(q) Σ_{h unit} ‖S_h‖²` for any `S : ZMod q → ℂ`: expand the squared norm as a double sum over `h, h'`, swap, apply `DirichletCharacter.sum_char_inv_mul_char_eq` (present at the pin), and handle non-units (where `χ̄(h) = 0`). Each step stated and proved, never gestured at.
4. **Enlargement.** The primitive-character sum is at most the all-character sum, termwise nonnegative.

## Workstream 3. The transfer, assembled (own commits)

1. The per-modulus inequality `(q/φ(q)) Σ*_{χ mod q} ‖T(χ)‖² ≤ Σ_{h coprime, h<q} ‖S(h/q)‖²`, in exactly the form that sums.
2. `characterLargeSieve_holds : characterLargeSieve_obligation` — unconditional, from the per-modulus inequality summed over `q ≤ Q` and `largeSieveUniform_holds`.
3. `additiveToCharacterTransfer_holds : additiveToCharacterTransfer_obligation` — the explicit implication (which follows from the same proof with the additive hypothesis left abstract; prove it that way so the transfer is visibly independent of Brief 50's specific proof).
4. The primary-constant form: also state and prove the character form at `Q² + 2π⌊N/2⌋` (the sharper additive constant), as a corollary — the transfer is lossless and the theorem should show it.

## Workstream 4. Conductor reorganization (own commits — independent, explicit fracture point)

Prove `conductorReorganization_obligation` as a theorem: the sum over all characters of all moduli up to `Q` regrouped by conductor, each character the induction (`changeLevel`) of a unique primitive character of its conductor, fibers the multiples. Ingredients at the pin (Brief-51 inventory): `changeLevel_primitiveCharacter`, `primitiveCharacter_isPrimitive`, `conductor_dvd_level`, `changeLevel_injective`. This is finite combinatorics consumed by the *next* brief (the coprime large sieve's imprimitive-character handling); it does **not** feed WS3. **If it stalls, stop and report with the exact remaining gap — WS1–3 is a coherent deliverable on its own.** Do not weaken the statement.

## Workstream 5. Freeze (own commits)

1. Notebook Brief-52 section with the strict honesty frame: the character large sieve is an unconditional inequality about finite character sums, with no arithmetic content beyond character orthogonality and Gauss-sum norms; **not** a distribution estimate; proves nothing about primes in progressions; Siegel–Walfisz untouched; the constant is the relaxed one.
2. Route-document dated pointer note; README one accurate sentence; the obligation register in `docs/sg_character_large_sieve.md` updated: which obligations are now theorems, which remain open (type-II, canonical sharp sieve, Siegel–Walfisz).
3. `FINGERPRINT_brief52.txt` covering all new declarations; `AxiomAudit.lean` extended. Frozen tracks untouched: everything from Briefs 21–51 bit-identical except spec-permitted `AxiomAudit.lean`/`check.sh`/`ARCHITECTURE.md`. In particular the Brief-51 obligation declarations are **bit-identical**.
4. Full `check.sh` at the final state; report `CHECK_EXIT` and the piecewise verification.
5. Create the local tag `brief-52`. Do not push it.

## Constraints

- Everything at standard axioms; no `sorry`, `native_decide`, new axioms, or soundness-weakening `set_option`s.
- No edit to any Brief-48/50/51 declaration. Amendment, if ever needed, is by addition and decided with the reviewer.
- No sharpening of the additive constant, no coprime-form large sieve, no bilinear estimate, no Vaughan identity — those are later briefs.
- Honesty frame load-bearing: no docstring presents this as progress on prime distribution.
- Small green commits. Nothing pushed except Step 0.

## Out of scope

- The coprime-form (variance) large sieve and everything bilinear.
- The elementary Gauss-norm derivation unless WS1 item 2 forces it.
- Siegel–Walfisz and every analytic obligation other than the three named above.

## Report

Per workstream: whether the frozen statements were true and well-formed as written (and the `Fintype`-instance diagnosis); the Gauss-norm route chosen and the measured import cost; the bridging lemma as stated; the exact constants of the character theorem in both forms; how the non-coprime `n` and `q = 1` edge cases were handled; whether WS4 closed or the fracture was taken, and if fractured the exact remaining gap; all stalls and deviations; freeze and audit results.

## Rules (unchanged)

- Do not post anything anywhere. No public claims, no "novel"/"new"/"discovery" wording in committed text.
- Scratch files live only inside the repository at gitignored paths (`tmp/`).
