# Math Atlas: Brief 50

Large-sieve foundations: the additive large sieve inequality, attacked unconditionally

This is a **capability brief**. The large sieve is the one missing analytic ingredient on the tier-2 route whose proof is finite harmonic analysis rather than deep analysis — no zero-free regions, no L-functions, no ineffective constants. It is required downstream (the additive form feeds the character form, which feeds every Bombieri–Vinogradov-type input), it does not exist in mathlib at the pin, and its proof decomposes cleanly into finite algebra plus one isolated piece of one-variable calculus. This brief builds the finite-algebraic superstructure completely, proves the analytic core as a standalone reusable theorem, and assembles the additive large sieve inequality — or, at the fracture point, delivers everything except final assembly with the exact remaining gap machine-checkably visible. **No distribution estimate is touched. No Chen-type claim is advanced. This brief is infrastructure, and every docstring must say so.**

## Step 0. Push the preceding brief

Verify `git status` clean. `git push origin master` (never force) — master carries the five Brief-49 commits `0322b06…e147bca` plus three review-side commits (paper update `59da050`, docx-format fix `c75c6f6`, README lint cleanup `0a4c8b3`); if the push is rejected, stop and report rather than force or rebase. Then push the `brief-49` tag — it points at `e147bcac82a83547fa9f6a0538c576bd3d102119` — and verify both with `git ls-remote`. For this brief's own tag `brief-50`: create it locally at the end, **do not push** it until the reviewer asks.

## T0. Housekeeping (own commit)

Commit `specs/math-atlas-brief-50.md` unchanged.

## Workstream 1. The audit (own commit)

Produce `docs/sg_large_sieve.md` §§1–4, before any other Lean in this brief. Four decisions, each fixed before proof work:

1. **The proof-strategy costing, compilation-verified.** Cost the candidate routes to the additive large sieve inequality — at minimum: **(a)** the Gallagher calculus route (a Sobolev-type pointwise inequality on an interval, summed over disjoint Farey neighborhoods); **(b)** kernel/duality routes (norm-duality reduction plus explicit majorant weights). For each: the exact lemmas required, and — the Brief-47 discipline — **compilation-verified presence at the pin** of every calculus ingredient before any proof attempt: FTC for interval integrals (`Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean` exists at the pin), Cauchy–Schwarz or Hölder in a form consumable for integrals of continuous functions on intervals, integrals of complex exponentials over intervals, the `ContDiff`/`deriv` plumbing for trigonometric sums. Anything absent is itself a costed sub-deliverable, not a surprise.
2. **The constant decision.** The canonical constant is `(N + Q²)`, but achieving it needs Selberg-grade sharpness (extremal-function methods — deeper); the Gallagher route naturally delivers constants of shape `(πN + Q²)` or similar. The audit must determine from the literature how the large sieve is actually *consumed* in the Bombieri–Vinogradov-type arguments downstream (regime `N` and `Q` comparable-scale, all savings logarithmic) and answer plainly: is the constant in the `N` coefficient load-bearing downstream, or absorbed? The three honest outcomes: **exact** — target `(N + Q²)` as stated in `largeSieve_obligation`; **relaxed** — target an explicit `(c₁N + c₂Q²)` with `c₁, c₂` named constants, justified by the consumption analysis; **sharp-or-nothing** — if the consumption analysis shows the exact constant matters, say so and re-scope (this outcome would be reported, not silently worked around). The decision is written down with evidence.
3. **The dependency positioning.** Verify (machine-checked inventory) that `largeSieve_obligation` is currently a standalone Prop consumed by nothing in the library — it is an *enabler* obligation (machinery toward the distribution inputs), not a direct hypothesis of the chain. Document what this brief's theorem does and does not change in the map: the theorem is reusable infrastructure; the map's obligation structure is untouched except as item 2's decision strictly requires, and any amendment to `largeSieve_obligation` itself is made transparently with the old and new forms both documented.
4. **The exact statement shapes.** Fix, before any proof: the trigonometric-sum definition matching the obligation's `e(hn/q)` shape, the precise finite-algebra lemmas of WS2 — including the exact integer-centering theorem of WS2 item 3, hypotheses and all — the exact inequality WS3 will prove (constants explicit — no "for some constant"), and the assembly reduction of WS4. Checkpoint: document complete, statement shapes fixed, strategy and constant decided. Only then Lean.

## Workstream 2. The finite-algebraic superstructure (own commits)

New file(s) under `PsiQ2/SophieGermain/LowerBound/` or a new `PsiQ2/Analytic/` directory if the audit judges the material track-independent — the decision documented. Unconditional finite algebra, no analytic input anywhere:

1. **Farey spacing.** For distinct rationals `h/q ≠ h'/q'` in `[0, 1)` with `1 ≤ q, q' ≤ Q`: their circular distance on `ℝ/ℤ` is at least `1/Q²` — including the wraparound case, which must be handled explicitly, not ignored. Pure arithmetic of `|hq' − h'q| ≥ 1`.
2. **Trigonometric sums.** The finite sum `S a M N x = Σ_{n ∈ Ico M (M+N)} a n * e(nx)` as a defined object, with its algebra: conjugation, the expansion of `‖S‖²` as a double sum, differentiation of the finite sum term-by-term (the derivative is `2πi Σ n·a n·e(nx)` — finite algebra over `deriv` plumbing).
3. **The frequency translation, as a named theorem with exact hypotheses.** The centering frequency `m₀` must be an **integer**: for the window `Ico M (M+N)` choose `m₀ ∈ ℤ` (for instance the rounded midpoint) and prove the precise bound on `|n − m₀|` for `n` in the window — the exact floor/ceiling form stated in the theorem, not a loose `≤ N/2`. The periodicity point is load-bearing and must be explicit in the proof: only for integer `m₀` is the phase factor `e(m₀ x)` ℤ-periodic, so only then does the translated sum remain a genuine function on the circle `ℝ/ℤ` — a half-integer center would silently break the periodicity that the circle integration of WS4 relies on. The theorem packages the full content: the factorization `S x = e(m₀ x) · Σ_{n} a n · e((n − m₀) x)`, the norm invariance `‖S x‖` unchanged, the ℤ-periodicity of the translated sum, and the exact frequency bound — all four as named conclusions.
4. **Finite Fourier orthogonality.** `∫₀¹ e(kx) dx = 0` for nonzero integers `k` and `= 1` for `k = 0`, the termwise integration of finite sums, and the Parseval identity `∫₀¹ ‖S x‖² dx = Σ ‖a n‖²` — elementary calculus instances, but each one stated and proved, never gestured at. The derivative form `∫₀¹ ‖S' x‖² dx = 4π² Σ n² ‖a n‖²` and its translated bound.

## Workstream 3. The analytic core, standalone (own commits)

1. **The pointwise inequality.** The Sobolev/Gallagher-type lemma selected in WS1, in its exact audited shape: for a continuously differentiable `f : ℝ → ℂ` and an interval of length `δ`, the squared value `‖f‖²` at the controlled point bounded by explicit integral means of `‖f‖²` and the `f·f'` cross-term over the interval — constants exactly as the audit fixed them. This theorem has **zero arithmetic content**: it is a reusable piece of one-variable calculus, and its docstring must present it as such.
2. **The specialization.** The cross-term estimate applied to trigonometric sums: Cauchy–Schwarz separating `∫‖S·S'‖` into the Parseval pieces of WS2 item 4, the derivative norm controlled through the translation — the exact chain the assembly will consume, proved once here.

## Workstream 4. Assembly (own commits — explicit fracture point)

1. **The disjointness argument, proved on the circle.** The Farey arcs of length `δ` centered at the Farey points are disjoint *modulo 1* by WS2 item 1 — not necessarily disjoint as ordinary intervals on the real line, since arcs centered near `0` or `1` wrap around the circle. The assembly must machine-prove, not assume, the key comparison: **the sum of the integrals over the Farey arcs is bounded by the integral over the whole circle**. The wraparound arcs must be handled explicitly — either by integrating over the circle `ℝ/ℤ` throughout, or by splitting each wraparound arc at the boundary and transporting the pieces using the periodicity established in WS2 — and each step named. A proof that mishandles the arcs near `0` and `1` is the classic failure mode of this argument; this requirement exists specifically to prevent it.
2. **The large sieve theorem.** The assembled inequality in the audit-decided shape, as a standalone theorem `large_sieve_inequality` (or the audited name) — unconditional.
3. **The relationship to the obligation, machine-checked.** Exactly one of: the theorem *is* `largeSieve_obligation` (exact outcome — the obligation converts from Prop to theorem, a milestone recorded in the docs); or the theorem is the audited relaxation, with the relationship to `largeSieve_obligation` stated precisely and the obligation itself amended or kept exactly as the WS1 decision documented — never silently diverging.
4. **The downstream-consumption note, in every outcome.** A section of `docs/sg_large_sieve.md` recording precisely what it would take to consume the theorem as actually proved in the eventual character-form large sieve and the distribution arguments: the amplification path from the additive to the character form (character orthogonality, the exact decomposition step), the interface shape the proved theorem offers (window form, uniformity in parameters, constants as proved), any gap between what is proved and what the amplification consumes, and — if the constant was relaxed — whether the relaxation propagates harmlessly or materially into the character form and the BV-type arguments, with evidence. This note is required in *all* outcomes — exact, relaxed, or fractured (in the fracture case, written for the theorem as it would be assembled). A correct theorem whose interface does not fit the next brief is a failure this note exists to make visible.
5. **Fracture discipline.** If assembly stalls in integration plumbing irrecoverably, **stop and report**: WS1–WS3 — the finite superstructure plus the standalone analytic core, with the exact remaining reduction documented — is a coherent, valuable brief. Do not consume the brief forcing assembly; do not weaken the theorem's statement to close it.

## Workstream 5. Freeze (own commits)

1. Notebook Brief-50 section with the strict honesty frame: the large sieve is an unconditional inequality about exponential sums; it is **not** a distribution estimate, proves nothing about primes in arithmetic progressions by itself, and advances no Chen-type claim — it is infrastructure toward infrastructure.
2. Route document dated pointer note; README status block, one accurate sentence.
3. `FINGERPRINT_brief50.txt` covering all new declarations; `AxiomAudit.lean` extended. Frozen tracks untouched: all Brief-44/45/47/48/49 files bit-identical except spec-permitted `AxiomAudit.lean`/`check.sh`.
4. Full `check.sh` at the final state; report `CHECK_EXIT` and the piecewise verification.
5. Create the local tag `brief-50`. Do not push it.

## Constraints

- Everything at standard axioms; no `sorry`, `native_decide`, new axioms, or soundness-weakening `set_option`s.
- No sharpness optimization beyond the WS1 constant decision — Selberg extremal methods are explicitly out of scope even if they would improve constants.
- No multiplicative or character forms of the large sieve — the amplification is a future brief, not this one. No application of the theorem to anything.
- No proof attempt on Siegel–Walfisz, any distribution estimate, or any other obligation.
- The unconditional-but-infrastructure framing is load-bearing: no docstring may present the large sieve as progress on prime distribution by itself.
- Small green commits. Nothing pushed except Step 0.

## Out of scope

- The character-form large sieve and everything downstream of it.
- Any use of the theorem inside the Chen map — integration is future work.
- Amending any obligation other than `largeSieve_obligation` itself, and that only per the WS1 decision.

## Report

Per workstream: the audit's three decisions with their evidence (strategy, constant, positioning — including the compilation-verified ingredient inventory); which proof route was taken and why; the exact constant achieved and how it compares to the canonical form; the integer centering theorem as stated (center, exact frequency bound, periodicity conclusion); how the circle-integration comparison was proved and how the wraparound arcs were handled; the downstream-consumption note's verdict; the finite superstructure's completeness; the analytic core as stated; whether assembly closed or the fracture was taken, and if fractured, the exact shape of the remaining gap; all stalls and deviations; freeze and audit results.

## Rules (unchanged)

- Do not post anything anywhere. No public claims, no "novel"/"new"/"discovery" wording in committed text.
- Scratch files live only inside the repository at gitignored paths.
