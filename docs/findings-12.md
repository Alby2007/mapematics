# Brief 12 — findings

**Status: in progress — sections marked [PENDING] fill in as the pipeline completes.**

## Headline deviations (read first)

1. **Calibration gate below bar**: Tier 2 calibration reached **3 of 7** automatic
   refutations against the brief's pass mark of 5 of 7. Fourteen improvement
   iterations were run; the four misses are structural (mathlib has no
   `Fintype (Subgroup G)` instance anywhere; `Set.ncard`/`encard` are
   noncomputable by design; no noncommutative polynomial arithmetic automation;
   cal-4 has three stacked obstructions including an extraction-fidelity
   defect). Hand-solving was forbidden and would not have helped: even perfect
   engineering caps at 5/7 given the two impossible-by-structure rows.
   Full analysis: `data/generalise_v4/calibration.json`. Decision record:
   `docs/decisions.md`. [deviation, disclosed at freeze]
2. [PENDING any further deviations]

## Time plan vs actual

| part | planned | actual |
|---|---|---|
| Part 0 + A | <= 1 h | ~55 min |
| Part B calibration | (not stated) | ~2.5 h |
| Part C census | (not stated) | [PENDING] |
| Part D comparisons | (not stated) | [PENDING] |
| Part E–G | (not stated) | [PENDING] |

## Brief 11 corrections applied

- pos 4 rescored `already_general` (reviewer's alt proof compiles —
  `MvPolynomial.hom_bind₁`).
- pos 11 `trivial`; pos 14/16 `cosmetic`; pos 24 `invalid_operator`.
- timing misattribution fixed (overruns were pos 3/29).
- full details in `docs/findings-11-corrections.md`.

## Calibration (B2)

3 of 7 automatic — see `data/generalise_v4/calibration.json` for the complete
per-family record. The three hits span three independent automation mechanisms:

| row | witness | probe | winning tactic |
|---|---|---|---|
| cal-2 orderOf-dvd-card | ZMod 4 | x = 0 | prelude + `rw [orderOf_zero]; norm_num` |
| cal-3 isOfFinOrder | Multiplicative ℕ | ofAdd 1 | `simp [isOfFinOrder_iff_pow_eq_one]` |
| cal-5 isdomain-iff-prime | ZMod 2 | I = ⊤ | `rw [Ideal.isPrime_iff]; tauto` |

Structural misses: cal-1 (no Fintype Subgroup instance in mathlib — verified),
cal-4 (three stacked obstructions), cal-6 (ncard noncomputable), cal-7
(noncommutative polynomial arithmetic). Notably: `decide` never fired anywhere
in calibration — finite evaluation is impossible for all seven rows because
`orderOf`, `Set.ncard` and quotient/subgroup types lack decision procedures.
The frozen tactic list therefore centers on probe-mode chains.

## The census (C)

**Pool**: 116 gate-passing candidates of 244 regenerated (128 excluded by the
fixed elaboration gate — genuine non-elaborating weakenings, mostly polynomial/
fraction-ring bodies that still require the dropped field instances; the gate
is elaboration-tested both directions). Frozen at `brief-12-freeze-census`.

**Harness validity saga (read this before any number)**: the census was run
three times. Run 1 produced 1,385 vacuous hit blocks (partial probe assignment
generated wrong-arity existential witnesses). Run 2 after the arity repair
still produced 1,316 vacuous hit blocks — root-caused to **Lean's `maxErrors`
option (default 100) halting elaboration of each batch file part-way**, so
blocks past the cutoff were never compiled and counted as hits. Both runs
archived as invalid, never analyzed. Run 3 with both repairs (plus a
type-instantiation completeness guard and a truncation-never-counts-hits
guard) is the sole measurement reported. Full disclosure in decisions.md.

**Tier-2 scope**: 35/116 candidates are single-type-variable statements and
therefore inside tier 2's frozen instantiation design; 81/116 (algebra towers,
multi-variable polynomial/module statements) are reachable only by tier 1 in
this brief. This is a frozen-design limitation, disclosed not repaired.

**Outcomes** (116 candidates): **3 already_general, 4 refuted_tier2,
109 unresolved** — the expected shape per the brief's notes.

Tier-1 hits (already general in mathlib, `exact?` closed the weakened form):
- `FiniteField.isSplittingField_of_card_eq` (field→divisionring) [map]
- `FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic` (field→divisionring) [map]
- `Polynomial.degree_pos_of_irreducible` (field→divisionring) [unguided]
- conceptual note: the two finite-field hits are vacuous-by-Wedderburn as
  mathematics (every finite division ring is a field) though NOT by the
  frozen instance-recovery cosmetic rules — labelled here, not relabelled.

Tier-2 refutations — all four in calibration-proven families, all probe `0`/⊤:
1. `Ideal.Quotient.isDomain_iff_prime` (isdomain→nozerodivisors): refuted by
   the trivial quotient I = ⊤ over trivialring, ZMod 2, ZMod 4 —
   `rw [Ideal.isPrime_iff]; tauto`. The Brief-11 pos27 mechanism, automatic.
2. `isOfFinOrder_of_finite` (finite-drop): refuted by the zero element of any
   monoid-with-zero (Multiplicative ℤ/ℕ probes ofAdd 1, ZMod 2, ZMod2²) —
   `simp [isOfFinOrder_iff_pow_eq_one]`.
3-4. `orderOf_dvd_natCard` (finite-drop, two duplicate pool rows): refuted by
   x = 0 in ZMod n (n=2,3,4,6,8) and 2×2 matrices over ZMod 2 —
   `rw [orderOf_zero]; norm_num` family; orderOf 0 = 0 ∤ natCard.

**Verification**: every unique hit instantiation (20) recompiles standalone
with correct arity; the test suite enforces no-truncation, completeness,
faithfulness, and the tactic-selectivity signature (`decide`/`tauto` hit
NOTHING — exactly as calibration predicted, since orderOf is noncomputable).

## The powered comparison (D1)

Frozen plan (analysis_plan.json): primary metric tier1+tier2 resolution rate,
one-sided Fisher in the pre-registered direction, two-sided alongside, CMH
stratified by operator; cosmetic rows excluded (5 of 116).

| arm | resolved | unresolved | rate |
|---|---|---|---|
| guided (map evidence, n=48) | 6 | 42 | 12.5% |
| unguided (n=63) | 1 | 62 | 1.6% |

- **pre-registered one-sided Fisher (guided LOWER): p = 0.998 — null**
- two-sided Fisher: p = 0.041
- CMH stratified by operator: χ² = 6.12, **p = 0.013**

Interpretation. The pre-registered directional test is null, full stop — there
is no evidence that guided candidates resolve LESS under identical automated
treatment. What the data instead shows is a significant association in the
reverse direction: map-evidence candidates resolve at ~8× the rate of unguided
ones, robust to operator stratification. Honest caveats: (i) the absolute
event count is tiny — 7 resolved candidates total; (ii) the pre-registered
test was the one-sided one and it is null, so the reverse-direction result is
a reported association, not a confirmed pre-registered hypothesis; (iii) the
plausible mechanism is not "the map causes resolvability" but selection —
map-evidence candidates derive from textbook-central theorems whose weakenings
are precisely the ones either already in mathlib or refutable on canonical
small structures (the witness library is textbook-shaped too). Power: the
frozen power statement covers the actual 48/63 group sizes (see B3 artifacts);
the observed effect, if real, is large enough to detect even at these sizes.


## The powered comparison (D1)

[PENDING]

## The agent tier (D2)

Arms frozen at `brief-12-freeze-agent` (hash e76736793ef1): 15 guided + 15
unguided operator-matched pairs from census-unresolved non-cosmetic candidates,
seeded interleaved order, harness-enforced 8-minute windows, Lean file required
per attempt, `cursory` labels written by the harness not the agent.

**Completion: partial — positions 0..N of 30** (the harness-validity repairs
consumed the session's compile budget; the frozen order survives for
continuation, per the frozen-order rule). Per-position outcomes below; the
guided-vs-unguided comparison is NOT meaningful on a partial run — Brief 11's
central lesson — and none is drawn. [compiles-tagged outcomes only]

## PR packages (E)

[PENDING — for meaningful results only]

## Claims ledger v2

All claims in this document carry compiles-vs-meaningful strength tags per A4.
Only `meaningful` results are called generalisations.
