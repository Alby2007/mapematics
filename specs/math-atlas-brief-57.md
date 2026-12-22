# Math Atlas: Brief 57

The coprime large sieve, part 1 — discharging the obligation

This is a **single-theorem proof brief**, and an unusually well-specified one: the proof already exists, written line by line in `docs/sg_character_large_sieve.md` §13.9.2, verified algebraically in review and numerically by two independent test harnesses. The target is the frozen `coprimeVarianceLargeSieve_obligation` (`CoprimeVarianceObligation.lean`, fingerprint-pinned in `FINGERPRINT_brief56.txt`): the q-weighted coprime-class variance `≤ Q(Q+N)·Σ‖aₙ‖²` with constant exactly 1, for arbitrary complex sequences. The work is finite-algebra glue — the variance expansion, the window count bound, the coprime-class partition — costed at 400–800 lines. Even when complete, the result is an unconditional **elementary** inequality about arbitrary coefficient sequences: no sieve machinery enters it, it is not a distribution estimate, not a Bombieri–Vinogradov result, nothing about primes in arithmetic progressions; every docstring must say so, including the word *elementary* where a reader might otherwise assume large-sieve content.

## Step 0. Push the preceding state

Verify `git status` clean. `git push origin master` (never force) — master carries the Brief-56 commits through `51020f0` plus review-side commits through `a00bbfa`; if rejected, stop and report. Then push **both** pending tags: `brief-55` (at `b280689d7c900c26de71fab2f72ea18ffbf10d02`) and `brief-56` (at `51020f078c378658392b42a8c776cb5537a61e91`). Verify all three with `git ls-remote`. For this brief's own tag `brief-57`: create it locally at the end, **do not push** it until the reviewer asks.

## T0. Housekeeping (own commit)

Commit `specs/math-atlas-brief-57.md` unchanged.

## Workstream 1. The finite-algebra infrastructure (own commits)

The three exact pieces the proof stands on, each as a standalone lemma, in dependency order. Follow §13.9.2 — do not re-derive or "improve" the arrangement:

1. **The coprime class partition** (exact identity): for the coprime classes `a` of `q`, summing the windowed class sums over coprime `a` gives the coprime-restricted total — in the project's terms, `Σ_{a ∈ coprime classes} classSumNat q M N cf a = characterSum q M N cf 1`. The pointwise content: `n ≡ a (mod q)` with `(a,q)=1` iff `(n,q)=1`, exactly.
2. **The variance expansion** (exact identity, complex): `Σ_{(a,q)=1} ‖Z(q,a) − M_q‖² = Σ_{(a,q)=1} ‖Z(q,a)‖² − φ(q)·‖M_q‖²` where `M_q = (q.totient)⁻¹ · characterSum q M N cf 1` — the cross term is exactly `−2φ‖M‖²` by item 1. Hence the `≤` form dropping the nonpositive term. Watch the `q = 1` edge: `φ(1) = 1`, the single class, deviation zero — it must fall out, not be patched.
3. **The window count bound**: any residue class meets the window `Ico M (M+N)` in at most `N/q + 1` integers — as a finset-cardinality fact. **This is the expected friction point**: nat-division vs real-division form. Choose the form that makes the final arithmetic exact (a nat form like `q·card ≤ N + q` or `card ≤ N/q + 1` cast carefully); state the choice in the commit message. Check mathlib for existing arithmetic-progression counting before writing one (`Ioc_filter_dvd_card_eq_div` was inventory-confirmed in Brief 54 for a related count).

## Workstream 2. Per-class Cauchy–Schwarz and the per-modulus inequality (own commits)

1. **Counting Cauchy–Schwarz for complex sums**: `‖Σ_{n∈s} aₙ‖² ≤ card(s)·Σ_{n∈s}‖aₙ‖²` — check first whether Brief 53's `norm_sq_characterSum_changeLevel_le` proof already contains a reusable form of exactly this; reuse before rewriting.
2. **The per-modulus inequality** (the assembly of WS1): for each `q ∈ [1,Q]`, `q·Σ_{(a,q)=1}‖Z(q,a) − M_q‖² ≤ (N+q)·Σ_{n∈window}‖aₙ‖²` — steps 2–4 of §13.9.2: per-class CS applied inside the coprime-class sum, the partition identity of item 1 reindexing the mass sum, enlargement from coprime `n` to all `n` of the window by nonnegativity of squares, multiplication by `q`.

## Workstream 3. The theorem (own commit)

Sum the per-modulus inequality over `q ∈ Icc 1 Q`: `Σ_{q=1}^Q (N+q) = N·Q + Q(Q+1)/2 ≤ NQ + Q² = Q(Q+N)` for `Q ≥ 1` — exact finite arithmetic. Discharge:

```
theorem coprimeVarianceLargeSieve_holds : coprimeVarianceLargeSieve_obligation
```

**The acceptance criterion is the frozen obligation proved exactly as written** — no restatement, no weakening, no added hypothesis. The support hypothesis in the obligation is part of the frozen shape; if it turns out to be unused, that is fine — do not remove it.

## The stop-and-report clause

If a step's Lean form resists past ordinary compile friction — the count bound's division bookkeeping is the expected candidate — stop, record exactly which step and what the obstruction is, and report. Do not restate the theorem around the obstruction. There is no fracture ladder here because there is no mathematical uncertainty: the arrangement is fixed and verified.

## Workstream 4. Freeze (own commits)

1. Notebook Brief-57 section, strict honesty frame: the coprime large sieve part 1 is an **elementary** unconditional inequality about arbitrary coefficient sequences — no sieve input anywhere in its proof — not a distribution estimate, no new lower bound for prime pairs, no Sophie Germain infinitude consequence; part 2 (the equidistribution-conditional improvement, where genuine sieve content lives) and the type-II estimate remain open; Siegel–Walfisz untouched; the Brun survivor lower bound remains the project's only unconditional lower-bound result.
2. Route pointer; README one accurate sentence; obligation register updated (`coprimeVarianceLargeSieve_obligation` discharged).
3. `FINGERPRINT_brief57.txt` for all new declarations; `AxiomAudit.lean` extended; frozen tracks bit-identical except spec-permitted `AxiomAudit.lean`/`check.sh`/`ARCHITECTURE.md`.
4. Full `check.sh`; report `CHECK_EXIT` and piecewise verification.
5. Local tag `brief-57`. Do not push.

## Constraints

- Everything at standard axioms; no `sorry`, `native_decide`, new axioms, or soundness-weakening `set_option`s.
- Consumption discipline: nothing proved that the assembly does not consume.
- **Follow the fixed arrangement** — the proof is §13.9.2; rearrangement is scope creep.
- No edit to any fingerprint-pinned declaration; the frozen obligation is proved, not restated.
- Small green commits. Nothing pushed except Step 0.

## Out of scope

- Part 2 of Harper's 7.2 (the equidistribution-conditional improvement) and the type-II estimate — the next phase, where the character machinery returns.
- Vaughan's identity, BV assembly, well-factorable gluing, Siegel–Walfisz.
- The sharp additive large sieve constant.
- Sharper forms of the variance inequality itself (the `N + Q²`-type question) — scientifically interesting, not needed downstream.

## Report

Per workstream: the count-bound form chosen and why; what was reused from Brief 53 vs rewritten; the `q = 1` edge behavior; where the compile friction actually was versus the 400–800 costing; freeze and audit results; stalls and deviations.

## Rules (unchanged)

- Do not post anything anywhere. No public claims, no "novel"/"new"/"discovery" wording in committed text.
- Scratch files live only inside the repository at gitignored paths (`tmp/`).
