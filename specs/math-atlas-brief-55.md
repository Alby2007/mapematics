# Math Atlas: Brief 55

The coprime large sieve, part 1 — the dyadic-absorption assembly

This is a **single-theorem proof brief**. Every input is already a proved theorem at exact strength: the variance identity (`variance_identity_coprime_classes`), the conductor regrouping (`conductorReorganization_holds`), the imprimitive expansion with divisor weights (`norm_sq_characterSum_changeLevel_le`), the character large sieve (`characterLargeSieve_holds`, `characterLargeSieve_primary`), and the full divisor-arithmetic consumption table of Brief 54 (`DivisorArithmetic.lean`, rows L1–L7). The arrangement is sketched in `docs/sg_character_large_sieve.md` §10.2 and costed at 500–900 lines — the most intricate finite bookkeeping the project has attempted. **The acceptance criterion is the complete theorem, whole: the exact part-1 statement fixed in §10.1, with an explicit constant. A successful compilation of components that merely point towards it is not a pass.** Even when complete, the result is an unconditional inequality about arbitrary coefficient sequences — not a Bombieri–Vinogradov estimate, no new lower bound for prime pairs, no infinitude result for Sophie Germain primes; the Brun survivor lower bound remains the project's only unconditional lower-bound result. Every docstring must say so.

## Step 0. Push the preceding brief

Verify `git status` clean. `git push origin master` (never force) — master carries the Brief-54 commits through `cd25f93` plus review-side commits `4b9c110` and `8063e1f`; if rejected, stop and report. Then push the `brief-54` tag (it points at `cd25f93bc7bc79203346c58b0413c681f473576b`) and verify both with `git ls-remote`. For this brief's own tag `brief-55`: create it locally at the end, **do not push** it until the reviewer asks.

## T0. Housekeeping (own commit)

Commit `specs/math-atlas-brief-55.md` unchanged.

## Workstream 1. The arrangement, fixed on paper first (own commit — before any proof Lean)

Append §12 to `docs/sg_character_large_sieve.md`: the complete assembly derivation, written out in exact Lean-shaped steps before any of it is formalized. Required content:

1. **The dyadic parameterization, fixed.** The conductor-block decomposition `d ∈ (R, 2R]` with `R = 2^{-j-1}Q`, the exact range of `j`, and how the block structure interacts with the sum over `r ≤ Q/d` — no hand-waving at the boundaries (`d = 1` exclusion, the `2 ≤ d` range, partial blocks).
2. **The per-block character-sieve application, exact.** For each dilated sum `Tₑ(χ₀)`, the window length `N/e` coupling: which window the character large sieve is applied at, with which exact constants (`π(N/e)`-type terms and the block-size terms), and how uniformity in `e` is preserved. This coupling is the audit's identified risk; the derivation must show it closing, step by step.
3. **The constant propagation, fully visible.** Track every constant from the inputs (the `e` of L1/L2/L6, the `(1+log·)ᵏ` powers and their dyadic absorption by L5/L6, the character sieve's `π` and the block constants) through to the end. **The output is an explicit closed real expression `C₁` — built from `e`, `π`, integers, and the dyadic series constants — not an existential, not "for some constant".** `C₁` may be large; it may not depend on `M, N, Q` or the sequence, and no factor outside it may correct the bracket.
4. **The bracket check.** The final right side must be exactly `C₁ · Q(Q+N) · Σ‖aₙ‖²` — the non-negotiable shape of §10.1. If the derivation produces any logarithmic or other extra factor, the arrangement has failed: record it and treat as the fracture condition below.

If this paper derivation does not close, stop the brief here and report — better a documented obstruction than a formalized detour.

## Workstream 2. The glue pieces (own commits)

The small lemmas the arrangement needs beyond the consumption table, each named in §12: the non-principal ⟺ conductor ≥ 2 restriction bookkeeping, the rearrangement glue over `q = dr`, the dyadic block partitioning as finite-set manipulation, and whatever the per-block sieve application needs in repackaging `Tₑ(χ₀)`'s window. Each is proved as consumed by the arrangement — the consumption discipline of Brief 54 continues.

## Workstream 3. The assembly (own commits)

The dyadic bookkeeping itself, ending at:

```
theorem coprime_large_sieve_part1 (N Q M : ℕ) (hN : 1 ≤ N) (hQ : 1 ≤ Q)
    (a : ℕ → ℂ) (hsupp : ∀ n, n ∉ Finset.Ico M (M + N) → a n = 0) :
    ∑ q ∈ Finset.Icc 1 Q, (q.totient : ℝ) *
      ∑ acls ∈ (Finset.range q).filter (fun x => x.Coprime q),
        ‖classSumNat q M N a acls -
          (q.totient : ℂ)⁻¹ * characterSum q M N a 1‖ ^ 2
      ≤ C₁ * Q * (Q + N) * ∑ n ∈ Finset.Ico M (M + N), ‖a n‖ ^ 2
```

with `C₁` the explicit closed expression fixed in WS1 — **the statement must match the §10.1 target verbatim modulo the concrete value of `C₁`**, including the `φ(q)` weight, the coprime-class filter, the principal-character mean, and the support hypothesis. No weakening of any component: not the bracket, not the uniformity, not the class set.

## The fracture

If the dyadic arrangement cannot be closed at the `Q(Q+N)` shape with an explicit constant — at any point, in WS1 or later — **stop. Do not prove a logarithm-bearing weakening, do not adjust the target, do not relax the constant to an existential.** Record exactly where the arrangement fails and what it would cost. The fallback deliverable is the WS1 derivation with the obstruction documented. A termwise rearrangement that reintroduces logarithmic losses is explicitly not acceptable even if it compiles — it would not be Harper's part 1.

## Workstream 4. Freeze (own commits)

1. Notebook Brief-55 section, strict honesty frame: if proved, the coprime large sieve part 1 is an unconditional inequality about arbitrary coefficient sequences — **not a Bombieri–Vinogradov estimate, no new lower bound for prime pairs, no infinitude result for Sophie Germain primes**; part 2 and the type-II estimate remain open; Siegel–Walfisz untouched; the Brun survivor lower bound remains the project's only unconditional lower-bound result.
2. Route pointer; README one accurate sentence; obligation register updated.
3. `FINGERPRINT_brief55.txt` for all new declarations; `AxiomAudit.lean` extended; frozen tracks bit-identical except spec-permitted `AxiomAudit.lean`/`check.sh`/`ARCHITECTURE.md`.
4. Full `check.sh`; report `CHECK_EXIT` and piecewise verification.
5. Local tag `brief-55`. Do not push.

## Constraints

- Everything at standard axioms; no `sorry`, `native_decide`, new axioms, or soundness-weakening `set_option`s.
- **The dyadic absorption is mandatory** — it is the mechanism the audit identified as essential; no termwise shortcut.
- **Constants visible throughout**: `C₁` explicit and closed; no hidden uniformity loss at any stage.
- **The theorem, whole**: the acceptance criterion is the exact §10.1 statement, not the components.
- Consumption discipline: nothing proved that the arrangement does not consume.
- No edit to any fingerprint-pinned declaration.
- The character sieve is consumed as a black box at the proved constants; the sharp `N + Q²` obligation is not approached.
- Small green commits. Nothing pushed except Step 0.

## Out of scope

- The coprime sieve part 2 (equidistribution-hypothesis version) and the type-II estimate (Proposition 7.4) — a later brief.
- Vaughan's identity, the BV assembly, the well-factorable gluing — conditional on the equidistribution hypothesis throughout, later.
- Siegel–Walfisz and everything analytic downstream.
- The sharp large sieve constant.

## Report

Per workstream: the fixed arrangement with the exact `C₁` expression verbatim; whether the paper derivation closed before formalization; the glue pieces and their consumption sites; whether the assembly closed at the exact target statement or where it stopped; if the fracture was taken, exactly which step failed and why; stalls and deviations; freeze and audit results.

## Rules (unchanged)

- Do not post anything anywhere. No public claims, no "novel"/"new"/"discovery" wording in committed text.
- Scratch files live only inside the repository at gitignored paths (`tmp/`).
