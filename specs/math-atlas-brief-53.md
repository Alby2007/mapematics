# Math Atlas: Brief 53

The coprime large sieve and the type-II bilinear estimate

This is the **first slice of the bilinear/Bombieri–Vinogradov machinery** (Option B of the Brief-51 decision document). Option B was priced there at four to eight brief-scale workstreams; it is **not one brief**. This brief takes the part with a coherent, checkable end-state: the coprime-form (variance) large sieve and the type-II bilinear estimate built on it — Harper's Theorem 7.2 and Proposition 7.4 — discharging `bilinearDistribution_obligation`. Vaughan's identity, the BV assembly, the well-factorable gluing and Siegel–Walfisz are **later briefs** and are out of scope here. **No distribution estimate for primes is proved: the type-II estimate is a statement about bilinear sums with arbitrary coefficient sequences. Every docstring must say so.**

**Why this is an audit-then-prove brief, and the correction that makes it one.** The Brief-51 audit costed the coprime-form packaging (node G6) as "small, repackaging, no new content". Harper's own text does not support that costing. Theorem 7.2's proof is *omitted* in his notes, and his proof of Proposition 7.4 explicitly proves only a **weaker** bound — one that gives Bombieri–Vinogradov only with the sum over `q` up to a small power of `x` — because "the proof of the stronger bound would require us to look inside the proof of Theorem 7.2". The stronger bound is the one that reaches the level `x^{1/2−ε}` the Chen chain needs. So the true cost of this brief's central step is unknown until the classical proof is read, and WS1 exists to settle it before any Lean.

## Step 0. Push the preceding brief

Verify `git status` clean. `git push origin master` (never force) — master carries the Brief-52 commits `54c4089…1c7c0ae` and the review-side paper commit `d582330` on top (HEAD `d582330aa402df8aff36a99005994f0d732a91c4`); if rejected, stop and report. Then push the `brief-52` tag (it points at `1c7c0aee98b33bc868874f15180dd437d02f9450`) and verify both with `git ls-remote`. For this brief's own tag `brief-53`: create it locally at the end, **do not push** it until the reviewer asks.

## What Brief 52 delivers for this brief to consume (all proved, standard axioms)

`PsiQ2/SophieGermain/LowerBound/CharacterTransfer.lean`: `primitive_expansion`, `gaussSum_mul_characterSum`, `norm_sq_characterSum` (`q‖T(χ)‖² = ‖Σ_h χ̄(h)S_h‖²` for primitive `χ`, Gauss norm from mathlib), `inner_char_sum`, `orthogonality_V` (`Σ_{χ mod q}‖Σ_h χ⁻¹(h)S_h‖² = φ(q)Σ_{h unit}‖S_h‖²`), `per_modulus_inequality`, `characterLargeSieve_holds`, `characterLargeSieve_primary`, `additiveToCharacterTransfer_holds`, and the bridge `stdAddChar_mul_eq_project_exp`. `ConductorReorganization.lean`: `sum_characters_eq_primitive_sources` (per modulus, all characters = sum over divisors `d` and primitive `χ₀` mod `d` of the induced character) and `conductorReorganization_holds`. Read these before planning; reuse, never re-prove.

**Lean lessons recorded by Brief 52 (audit §8.3 of `docs/sg_character_large_sieve.md`).** Multi-line nested big-operator terms inside equalities can mis-parse the `if h : c then … else …` position (the then-branch read as a `Prop`) — parenthesize innermost sum groups. `push_neg` is removed at the pin (use `omega` or `not_lt` rewriting); `dif_pos`/`dif_neg` are deprecated for `dite_eq_left`/`dite_eq_right`. Scratch Lean files live in `tmp/`, and bash heredocs on this machine are unreliable — write script files with the write tool.

## T0. Housekeeping (own commit)

Commit `specs/math-atlas-brief-53.md` unchanged.

## Workstream 1. The re-costing audit (own commit — the center of gravity)

Append to `docs/sg_character_large_sieve.md`. Literature opened and read at the specific statements, never memory. Decisions fixed before any proof Lean:

1. **The classical proof of the coprime large sieve, in full.** Find and read a complete proof of both parts of Harper's Theorem 7.2 (candidate sources: Davenport, *Multiplicative Number Theory*, ch. 27–28; Iwaniec–Kowalski ch. 7; Gallagher 1967; Montgomery's *Topics*, ch. 27 — verify by opening). Write the proof chain out: the variance identity (`Σ_{(a,q)=1}|Σ_{n≡a} aₙ − (1/φ(q))Σ_{(n,q)=1} aₙ|² = (1/φ(q)) Σ_{χ≠χ₀ mod q}|Σ aₙχ(n)|²`), the handling of **imprimitive** characters (where the coprimality condition `(n,q)=1` depends on `q` and interacts with the conductor — this is where the logarithmic losses enter), and — for the second part — the treatment of characters of small conductor through the equidistribution hypothesis, which is the source of the `√N log³Q/R` term.
2. **The exact target statements, with explicit constants.** Theorem 7.2 part 1 (`Q(Q+N)Σ|aₙ|²` shape) and part 2 (with the `R⁴` hypothesis and the improved bracket), and Proposition 7.4, each with every `≪` replaced by an explicit constant the proof actually yields. State the Lean shapes. Check each against edge cases (`Q = 1`, `U` or `V` small, `log` arguments equal to `1`) — the Brief-51 interface was written without proof, and **if `bilinearDistribution_obligation` as frozen is false or ill-formed as written, that is a finding**: report it; the remedy is an amendment by addition, never an in-place edit of a fingerprint-pinned declaration.
3. **The re-costed graph.** Re-cost G6, G9 and G3's consumption honestly from the proof of item 1 — lines, lemma count, mathlib dependencies, the new finite algebra the imprimitive handling requires. If the second part of Theorem 7.2 is materially larger than one workstream, **say so and split the brief**: the audit must state the revised cost of every remaining Option-B node and whether this brief's end-state is still reachable.
4. **The sharp-constant separation, confirmed from the proof.** The canonical `N + Q²` obligation (`largeSieve_obligation`, G7) is a **separate track** and stays one. Brief 50 and Brief 52 prove the relaxed constants (`πN + Q²`, primary `Q² + 2π⌊N/2⌋`), and this brief builds on those. From the proof chain of item 1, state with evidence whether *any* step of the classical argument for Theorem 7.2 or Proposition 7.4 consumes the sharp constant, or whether every `≪` absorbs it (the Brief-50 audit §2.2 expectation — here it must be checked against the actual proof, not repeated). If a step does require the sharp constant, report it as a finding and stop at that rung; do not pursue the Montgomery–Vaughan route inside this brief.
5. **The fracture ladder, fixed in advance.** (a) Theorem 7.2 part 1 alone; (b) plus part 2; (c) plus Proposition 7.4. Each rung is a coherent deliverable. State which rung the audit expects and where each fracture would leave the project. Record explicitly that rung (a) alone yields only the weak bilinear bound, insufficient for the Chen level — so (a) is infrastructure, not the goal.

## Workstream 2. The coprime reduction (own commits)

Unconditional finite algebra, consuming Brief 52's results:

1. The variance identity above, as a theorem, via character orthogonality over the coprime residue classes.
2. The imprimitive handling: grouping characters by conductor using Brief 52's `sum_characters_eq_primitive_sources` / `conductorReorganization_holds` (note these regroup *all* characters of a modulus by primitive inducer; the coprimality condition `(n,q)=1` is what the coprime form adds on top, and is where the audit's costing must be exact), expressing each imprimitive character sum through its primitive inducer on the coprime-to-`q` subsequence, and the exact bookkeeping of the resulting sum over moduli — in whichever form the WS1 proof chain fixed.

## Workstream 3. The coprime large sieve (own commits — explicit fracture rungs)

1. **Part 1**, unconditional: the `Q(Q+N)`-shape coprime-form inequality at the explicit constants of WS1, assembled from WS2 and the character large sieve of Brief 52.
2. **Part 2**, under the equidistribution hypothesis: the improved bracket, the hypothesis consumed exactly as stated (`‖·‖ ≤ √N‖a‖₂/R⁴`, for all `(a,r)=1`, `r ≤ Q`).

## Workstream 4. The type-II estimate (own commits)

Proposition 7.4 as a theorem: the triangle inequality and Cauchy–Schwarz decomposition via the `u ≡ h`, `v ≡ a_q h⁻¹` parametrization, the dyadic summation over `q ∈ (Q/2^{j+1}, Q/2^j]` applying Theorem 7.2 part 2 to the `v`-sum and part 1 to the `u`-sum, the `Σ 1/φ(q) ≪ log Q` input — and the resulting `bilinearDistribution_obligation` as a proved theorem with its explicit constants `C₁, C₂, C₃` exhibited. The max over coprime classes must be handled as in the frozen statement's finset-max form.

## Workstream 5. Freeze (own commits)

1. Notebook Brief-53 section with the strict honesty frame: bilinear estimates for arbitrary coefficient sequences; the equidistribution hypothesis is an **assumed hypothesis, not a theorem about primes**; nothing about primes in progressions is proved; Siegel–Walfisz (the discharge of that hypothesis for the primes' own coefficient sequence) is untouched and remains the wall.
2. Route pointer; README one accurate sentence; the obligation register updated.
3. `FINGERPRINT_brief53.txt` for all new declarations; `AxiomAudit.lean` extended; frozen tracks bit-identical (including all Brief-51/52 declarations) except spec-permitted `AxiomAudit.lean`/`check.sh`/`ARCHITECTURE.md`.
4. Full `check.sh`; report `CHECK_EXIT` and piecewise verification.
5. Local tag `brief-53`. Do not push.

## Constraints

- Everything at standard axioms; no `sorry`, `native_decide`, new axioms, soundness-weakening `set_option`s.
- **No edit to any fingerprint-pinned declaration**, including the Brief-51 obligations.
- **Every constant explicit.** No unspecified `≪`: where the literature writes one, the theorem carries a named constant — the project's explicit-threshold discipline holds through everything short of Siegel–Walfisz, and this brief is on the explicit side of the wall.
- **The sharp `N + Q²` obligation stays an open, separate item.** It is not pursued, weakened into, or merged with anything here; the relaxed constants are used throughout, and the obligation remains visible in the register as unproved.
- No Vaughan identity, no von Mangoldt, no BV assembly, no well-factorable gluing, no Siegel–Walfisz, no zero-free regions.
- If a step can only be fixed by attempting a deeper theorem than the audit costed, **stop and report** rather than force it; do not weaken any statement to close it.
- Small green commits. Nothing pushed except Step 0.

## Out of scope

- Everything after the type-II estimate: Vaughan's identity (G8), the type-I/BV assembly (G10), the well-factorable gluing (G13), the `wellFactorableBV`/`almostPrimeDistribution`/`nonConcentration` discharges (G14–G16), Siegel–Walfisz (G11–G12).
- The sharp additive constant (G7).

## Report

Per workstream: the re-costed graph and whether the brief's end-state stayed reachable; the source proof of Theorem 7.2 used (with location); the exact constants; the imprimitive handling as proved; whether any step consumed the sharp constant (with evidence); which fracture rung was reached; whether `bilinearDistribution_obligation` was true and well-formed as frozen; the revised cost of every remaining Option-B node; stalls and deviations; freeze and audit results.

## Rules (unchanged)

- Do not post anything anywhere. No public claims, no "novel"/"new"/"discovery" wording in committed text.
- Scratch files live only inside the repository at gitignored paths (`tmp/`).
